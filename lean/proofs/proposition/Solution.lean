import Target

private theorem vega_cases {P : VegaVertex 2 → Prop}
    (hr0 : P (.red 0)) (hr1 : P (.red 1))
    (hb0 : P (.blue 0)) (hb1 : P (.blue 1))
    (hg0 : P (.green 0))
    (hxr : P (.cycleX .red)) (hxb : P (.cycleX .blue)) (hxg : P (.cycleX .green))
    (hyr : P (.cycleY .red)) (hyb : P (.cycleY .blue)) (hyg : P (.cycleY .green))
    (hx : P .apexX) (hy : P .apexY) (v : VegaVertex 2) : P v := by
  cases v with
  | red j => fin_cases j <;> assumption
  | blue j => fin_cases j <;> assumption
  | green j => fin_cases j; exact hg0
  | cycleX c => cases c <;> assumption
  | cycleY c => cases c <;> assumption
  | apexX => exact hx
  | apexY => exact hy

private theorem fiber_count {n : ℕ} (f : Fin n → VegaVertex 2)
    (vertices : List (VegaVertex 2)) (distinct : vertices.Nodup) :
    {u | f u ∈ vertices}.ncard = (vertices.map (VegaClassSize f)).sum := by
  induction vertices with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨fresh, distinctTail⟩ := List.nodup_cons.mp distinct
    have split : {u | f u ∈ v :: vs} = {u | f u = v} ∪ {u | f u ∈ vs} := by
      ext u
      simp
    have disjoint : Disjoint {u | f u = v} {u | f u ∈ vs} := by
      refine Set.disjoint_left.mpr ?_
      intro u hu htail
      exact fresh ((show f u = v from hu) ▸ htail)
    rw [split, Set.ncard_union_eq disjoint, ih distinctTail]
    rfl

private theorem count_by_labels {n : ℕ} (f : Fin n → VegaVertex 2)
    (P : VegaVertex 2 → Prop) (vertices : List (VegaVertex 2)) (distinct : vertices.Nodup)
    (correct : ∀ v, P v ↔ v ∈ vertices) :
    {u | P (f u)}.ncard = (vertices.map (VegaClassSize f)).sum := by
  rw [← fiber_count f vertices distinct]
  congr 1
  exact Set.ext (fun u => correct (f u))

private theorem vega_degree_lower {n : ℕ} {G : SimpleGraph (Fin n)}
    {dY : Bool} {f : Fin n → VegaVertex 2} (hb : VegaBlowup G dY false f)
    (hm : OneThirdMinimumDegree G) (v : VegaVertex 2) (hv : VegaAllowed dY false v) :
    (n : ℚ) / 3 < (VegaDegree dY false f v : ℚ) := by
  obtain ⟨u, hu⟩ := hb.2.1 v hv
  have heq : G.neighborSet u = {j | VegaAdj dY false v (f j)} := by
    ext j
    change G.Adj u j ↔ VegaAdj dY false v (f j)
    simpa only [hu] using hb.2.2 u j
  have hd : n < 3 * VegaDegree dY false f v := by
    have h := hm u
    rw [heq] at h
    exact h
  have hcast : (n : ℚ) < 3 * (VegaDegree dY false f v : ℚ) := by exact_mod_cast hd
  linarith

private theorem count_vega_degree {n : ℕ} {dY : Bool} {f : Fin n → VegaVertex 2}
    (allowed : ∀ u, VegaAllowed dY false (f u))
    (v : VegaVertex 2) (hv : VegaAllowed dY false v)
    (vertices : List (VegaVertex 2)) (distinct : vertices.Nodup)
    (correct : ∀ j, (VegaForward v j ∨ VegaForward j v) ↔ j ∈ vertices) :
    VegaDegree dY false f v = (vertices.map (VegaClassSize f)).sum := by
  unfold VegaDegree
  rw [← count_by_labels f _ vertices distinct correct]
  congr 1
  ext j
  simp [VegaAdj, hv, allowed j]

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f blowup minDegree hIndex hRed
  subst i
  subst dR
  let w := VegaClassSize f
  let deg := VegaDegree dY false f
  let slack := VegaColorSlack dY false f
  let size := VegaBorderSize f
  change n ≤ 5 * (w .apexX + w .apexY + size .green + (w (.red 0) + w (.blue 1))) →
    15 * (w .apexX + w .apexY + size .green) ≤ 2 * n + 15 * (w (.red 0) + w (.blue 1)) → _
  intro hsum hdiff
  have total : n = w (.red 0) + w (.red 1) + w (.blue 0) + w (.blue 1) + w (.green 0) +
      w (.cycleX .red) + w (.cycleX .blue) + w (.cycleX .green) + w (.cycleY .red) + w (.cycleY .blue) + w (.cycleY .green) + w (.apexX) + w (.apexY) := by
    have all := count_by_labels f (fun _ => True) [.red 0, .red 1, .blue 0, .blue 1, .green 0,
        .cycleX .red, .cycleX .blue, .cycleX .green, .cycleY .red, .cycleY .blue, .cycleY .green, .apexX, .apexY] (by decide) (by
      intro v
      induction v using vega_cases <;> simp)
    have cardAll : {u : Fin n | True}.ncard = n := by
      simp [Set.ofPred_true]
    rw [cardAll] at all
    simpa only [w, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using all
  have border_r : size .red = w (.red 0) + w (.red 1) := by
    change {u | VegaBorderColor (f u) = some .red}.ncard = _
    simpa only [w, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_by_labels f (fun v => VegaBorderColor v = some .red) [.red 0, .red 1] (by decide) (by
        intro v
        induction v using vega_cases <;> simp [VegaBorderColor]))
  have border_b : size .blue = w (.blue 0) + w (.blue 1) := by
    change {u | VegaBorderColor (f u) = some .blue}.ncard = _
    simpa only [w, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_by_labels f (fun v => VegaBorderColor v = some .blue) [.blue 0, .blue 1] (by decide) (by
        intro v
        induction v using vega_cases <;> simp [VegaBorderColor]))
  have border_g : size .green = w (.green 0) := by
    change {u | VegaBorderColor (f u) = some .green}.ncard = _
    simpa only [w, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_by_labels f (fun v => VegaBorderColor v = some .green) [.green 0] (by decide) (by
        intro v
        induction v using vega_cases <;> simp [VegaBorderColor]))
  have degree_xr : deg (.cycleX .red) = w (.red 0) + w (.red 1) + w (.cycleY .blue) + w (.cycleY .green) + w (.apexX) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.cycleX .red) (by simp [VegaAllowed]) [.red 0, .red 1, .cycleY .blue, .cycleY .green, .apexX] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have degree_xb : deg (.cycleX .blue) = w (.blue 0) + w (.blue 1) + w (.cycleY .red) + w (.cycleY .green) + w (.apexX) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.cycleX .blue) (by simp [VegaAllowed]) [.blue 0, .blue 1, .cycleY .red, .cycleY .green, .apexX] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have degree_xg : deg (.cycleX .green) = w (.green 0) + w (.cycleY .red) + w (.cycleY .blue) + w (.apexX) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.cycleX .green) (by simp [VegaAllowed]) [.green 0, .cycleY .red, .cycleY .blue, .apexX] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have degree_yr : deg (.cycleY .red) = w (.red 0) + w (.red 1) + w (.cycleX .blue) + w (.cycleX .green) + w (.apexY) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.cycleY .red) (by simp [VegaAllowed]) [.red 0, .red 1, .cycleX .blue, .cycleX .green, .apexY] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have degree_yb : deg (.cycleY .blue) = w (.blue 0) + w (.blue 1) + w (.cycleX .red) + w (.cycleX .green) + w (.apexY) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.cycleY .blue) (by simp [VegaAllowed]) [.blue 0, .blue 1, .cycleX .red, .cycleX .green, .apexY] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have degree_yg : deg (.cycleY .green) = w (.green 0) + w (.cycleX .red) + w (.cycleX .blue) + w (.apexY) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.cycleY .green) (by simp [VegaAllowed]) [.green 0, .cycleX .red, .cycleX .blue, .apexY] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have degree_r0 : deg (.red 0) = w (.blue 0) + w (.blue 1) + w (.cycleX .red) + w (.cycleY .red) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.red 0) (by simp [VegaAllowed]) [.blue 0, .blue 1, .cycleX .red, .cycleY .red] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have degree_b1 : deg (.blue 1) = w (.red 0) + w (.red 1) + w (.cycleX .blue) + w (.cycleY .blue) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.blue 1) (by simp [VegaAllowed]) [.red 0, .red 1, .cycleX .blue, .cycleY .blue] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have degree_g0 : deg (.green 0) = w (.red 1) + w (.blue 0) + w (.cycleX .green) + w (.cycleY .green) := by
    simpa only [w, deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.sum_singleton, Nat.add_assoc] using
      (count_vega_degree blowup.1 (.green 0) (by simp [VegaAllowed]) [.red 1, .blue 0, .cycleX .green, .cycleY .green] (by decide) (by
        intro v
        induction v using vega_cases <;> norm_num [VegaForward]))
  have positive (v : VegaVertex 2) (allowed : VegaAllowed dY false v) :
      (n : ℚ) / 3 < (deg v : ℚ) :=
    vega_degree_lower blowup minDegree v allowed
  have positiveRedZero := positive (.red 0) (by simp [VegaAllowed])
  have positiveBlueOne := positive (.blue 1) (by simp [VegaAllowed])
  have positiveGreenZero := positive (.green 0) (by simp [VegaAllowed])
  have pxr := positive (.cycleX .red) trivial
  have pxb := positive (.cycleX .blue) trivial
  have pxg := positive (.cycleX .green) trivial
  have pyr := positive (.cycleY .red) trivial
  have pyb := positive (.cycleY .blue) trivial
  have pyg := positive (.cycleY .green) trivial
  have redSlack : slack .red = (deg (.cycleX .red) : ℚ) + deg (.cycleY .red) - 2 * (n : ℚ) / 3 := by
    dsimp [slack, VegaColorSlack, VegaSlack, deg]
    ring
  have blueSlack : slack .blue = (deg (.cycleX .blue) : ℚ) + deg (.cycleY .blue) - 2 * (n : ℚ) / 3 := by
    dsimp [slack, VegaColorSlack, VegaSlack, deg]
    ring
  have greenSlack : slack .green = (deg (.cycleX .green) : ℚ) + deg (.cycleY .green) - 2 * (n : ℚ) / 3 := by
    dsimp [slack, VegaColorSlack, VegaSlack, deg]
    ring
  have q_total := congrArg (fun value : ℕ => (value : ℚ)) total
  push_cast at q_total
  have q_hsum : (n : ℚ) ≤ 5 * ((w .apexX : ℚ) + w .apexY + size .green + (w (.red 0) + w (.blue 1))) := by exact_mod_cast hsum
  have q_hdiff : 15 * ((w .apexX : ℚ) + w .apexY + size .green) ≤ 2 * (n : ℚ) + 15 * (w (.red 0) + w (.blue 1)) := by exact_mod_cast hdiff
  have q_border_r := congrArg (fun value : ℕ => (value : ℚ)) border_r
  push_cast at q_border_r
  have q_border_b := congrArg (fun value : ℕ => (value : ℚ)) border_b
  push_cast at q_border_b
  have q_border_g := congrArg (fun value : ℕ => (value : ℚ)) border_g
  have q_degree_xr := congrArg (fun value : ℕ => (value : ℚ)) degree_xr
  push_cast at q_degree_xr
  have q_degree_xb := congrArg (fun value : ℕ => (value : ℚ)) degree_xb
  push_cast at q_degree_xb
  have q_degree_xg := congrArg (fun value : ℕ => (value : ℚ)) degree_xg
  push_cast at q_degree_xg
  have q_degree_yr := congrArg (fun value : ℕ => (value : ℚ)) degree_yr
  push_cast at q_degree_yr
  have q_degree_yb := congrArg (fun value : ℕ => (value : ℚ)) degree_yb
  push_cast at q_degree_yb
  have q_degree_yg := congrArg (fun value : ℕ => (value : ℚ)) degree_yg
  push_cast at q_degree_yg
  have q_degree_r0 := congrArg (fun value : ℕ => (value : ℚ)) degree_r0
  push_cast at q_degree_r0
  have q_degree_b1 := congrArg (fun value : ℕ => (value : ℚ)) degree_b1
  push_cast at q_degree_b1
  have q_degree_g0 := congrArg (fun value : ℕ => (value : ℚ)) degree_g0
  push_cast at q_degree_g0
  have sumSlack : slack .red + slack .blue + slack .green = (w .apexX : ℚ) + w .apexY := by
    linarith only [redSlack, blueSlack, greenSlack, q_degree_xr, q_degree_xb, q_degree_xg,
      q_degree_yr, q_degree_yb, q_degree_yg, q_total]
  have greenBound : slack .green ≤ (size .green : ℚ) - w (.red 0) - w (.blue 1) := by
    linarith only [greenSlack, q_degree_xg, q_degree_yg, q_degree_g0, positiveGreenZero, q_total, q_border_g]
  have redBound : (size .red : ℚ) - size .green ≥ slack .red := by
    linarith only [redSlack, q_degree_xr, q_degree_yr, q_degree_r0, positiveRedZero, q_total, q_border_r, q_border_g]
  have blueBound : (size .blue : ℚ) - size .green ≥ slack .blue := by
    linarith only [blueSlack, q_degree_xb, q_degree_yb, q_degree_b1, positiveBlueOne, q_total, q_border_b, q_border_g]
  have redX : w (.cycleX .green) ≤ w (.cycleX .red) := by
    have bound : (w (.cycleX .green) : ℚ) ≤ w (.cycleX .red) := by
      linarith only [redBound, redSlack, q_degree_xr, q_degree_yr, q_degree_yg, pxr, pyg,
        q_border_r, q_border_g]
    exact_mod_cast bound
  have redY : w (.cycleY .green) ≤ w (.cycleY .red) := by
    have bound : (w (.cycleY .green) : ℚ) ≤ w (.cycleY .red) := by
      linarith only [redBound, redSlack, q_degree_xr, q_degree_yr, q_degree_xg, pyr, pxg,
        q_border_r, q_border_g]
    exact_mod_cast bound
  have blueX : w (.cycleX .green) ≤ w (.cycleX .blue) := by
    have bound : (w (.cycleX .green) : ℚ) ≤ w (.cycleX .blue) := by
      linarith only [blueBound, blueSlack, q_degree_xb, q_degree_yb, q_degree_yg, pxb, pyg,
        q_border_b, q_border_g]
    exact_mod_cast bound
  have blueY : w (.cycleY .green) ≤ w (.cycleY .blue) := by
    have bound : (w (.cycleY .green) : ℚ) ≤ w (.cycleY .blue) := by
      linarith only [blueBound, blueSlack, q_degree_xb, q_degree_yb, q_degree_xg, pyb, pxg,
        q_border_b, q_border_g]
    exact_mod_cast bound
  change ∃ t j : VegaColor, ((t = .red ∧ j = .blue) ∨ (t = .blue ∧ j = .red)) ∧
    n ≤ 10 * size t ∧ slack j + slack .green ≤ (n : ℚ) / 15 ∧
    w (.cycleX .green) ≤ w (.cycleX j) ∧ w (.cycleY .green) ≤ w (.cycleY j)
  rcases le_total (slack .blue) (slack .red) with hr | hb
  · refine ⟨.red, .blue, Or.inl ⟨rfl, rfl⟩, ?_, ?_, blueX, blueY⟩
    · have bound : (n : ℚ) ≤ 10 * (size .red : ℚ) := by
        linarith only [q_hsum, sumSlack, greenBound, redBound, hr]
      exact_mod_cast bound
    · linarith only [q_hdiff, sumSlack, greenBound, hr]
  · refine ⟨.blue, .red, Or.inr ⟨rfl, rfl⟩, ?_, ?_, redX, redY⟩
    · have bound : (n : ℚ) ≤ 10 * (size .blue : ℚ) := by
        linarith only [q_hsum, sumSlack, greenBound, blueBound, hb]
      exact_mod_cast bound
    · linarith only [q_hdiff, sumSlack, greenBound, hb]
