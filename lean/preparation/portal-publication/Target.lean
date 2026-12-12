import Mathlib

inductive VegaColor where
  | red | blue | green
  deriving DecidableEq

inductive VegaVertex (i : ℕ) where
  | red : Fin i → VegaVertex i
  | blue : Fin i → VegaVertex i
  | green : Fin (i - 1) → VegaVertex i
  | cycleX : VegaColor → VegaVertex i
  | cycleY : VegaColor → VegaVertex i
  | apexX | apexY
  deriving DecidableEq

def VegaForward {i : ℕ} : VegaVertex i → VegaVertex i → Prop
  | .red j, .blue k => j.val ≤ k.val
  | .blue k, .green l => k.val ≤ l.val
  | .green l, .red j => l.val < j.val
  | .red _, .cycleX c | .red _, .cycleY c => c = .red
  | .blue _, .cycleX c | .blue _, .cycleY c => c = .blue
  | .green _, .cycleX c | .green _, .cycleY c => c = .green
  | .cycleX c, .cycleY d => c ≠ d
  | .apexX, .cycleX _ | .apexY, .cycleY _ | .apexX, .apexY => True
  | _, _ => False

def VegaAllowed {i : ℕ} (deleteY deleteRedZero : Bool) : VegaVertex i → Prop
  | .apexY => deleteY = false
  | .red j => deleteRedZero = false ∨ j.val ≠ 0
  | _ => True

def VegaAdj {i : ℕ} (deleteY deleteRedZero : Bool) (u v : VegaVertex i) : Prop :=
  VegaAllowed deleteY deleteRedZero u ∧ VegaAllowed deleteY deleteRedZero v ∧
    (VegaForward u v ∨ VegaForward v u)

def VegaBlowup {n i : ℕ} (G : SimpleGraph (Fin n))
    (deleteY deleteRedZero : Bool) (f : Fin n → VegaVertex i) : Prop :=
  (∀ u, VegaAllowed deleteY deleteRedZero (f u)) ∧
  (∀ v, VegaAllowed deleteY deleteRedZero v → ∃ u, f u = v) ∧
  ∀ u v, G.Adj u v ↔ VegaAdj deleteY deleteRedZero (f u) (f v)

def OneThirdMinimumDegree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u, n < 3 * (G.neighborSet u).ncard

noncomputable def VegaClassSize {n i : ℕ} (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  {u | f u = v}.ncard

def VegaBorderColor {i : ℕ} : VegaVertex i → Option VegaColor
  | .red _ => some .red
  | .blue _ => some .blue
  | .green _ => some .green
  | _ => none

noncomputable def VegaBorderSize {n i : ℕ} (f : Fin n → VegaVertex i) (c : VegaColor) : ℕ :=
  {u | VegaBorderColor (f u) = some c}.ncard

noncomputable def VegaDegree {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℕ :=
  {u | VegaAdj dY dR v (f u)}.ncard

noncomputable def VegaSlack {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i) (v : VegaVertex i) : ℚ :=
  (VegaDegree dY dR f v : ℚ) - (n : ℚ) / 3

noncomputable def VegaColorSlack {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i) (c : VegaColor) : ℚ :=
  VegaSlack dY dR f (.cycleX c) + VegaSlack dY dR f (.cycleY c)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i : ℕ), 2 ≤ i →
    ∀ (dY dR : Bool) (f : Fin n → VegaVertex i), VegaBlowup G dY dR f →
      OneThirdMinimumDegree G →
      ∀ hi : i = 2, dR = false →
        let q := VegaClassSize f (.red ⟨0, by omega⟩) +
          VegaClassSize f (.blue ⟨1, by omega⟩)
        let centers := VegaClassSize f .apexX + VegaClassSize f .apexY
        let green := VegaBorderSize f .green
        n ≤ 5 * (centers + green + q) →
        15 * (centers + green) ≤ 2 * n + 15 * q →
        ∃ t j : VegaColor, ((t = .red ∧ j = .blue) ∨ (t = .blue ∧ j = .red)) ∧
          n ≤ 10 * VegaBorderSize f t ∧
          VegaColorSlack dY dR f j + VegaColorSlack dY dR f .green ≤ (n : ℚ) / 15 ∧
          VegaClassSize f (.cycleX .green) ≤ VegaClassSize f (.cycleX j) ∧
          VegaClassSize f (.cycleY .green) ≤ VegaClassSize f (.cycleY j)
