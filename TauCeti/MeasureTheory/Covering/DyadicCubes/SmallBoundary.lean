/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.MeasureTheory.Covering.DyadicCubes.TreeOrder
public import TauCeti.MeasureTheory.Measure.Doubling

/-!
# Boundary layers of the cubes of a net tree

For a net tree `T`, the boundary layer `boundaryLayer T k z j` is the part of the cube `cube T k z`
at distance less than `δ ^ (k + j) / 6` from its complement, where `δ` is the scale of `T`. For
`δ ≤ 1 / 7` and a doubling measure its measure decays geometrically in `j`. This is Christ's
argument for the small-boundary estimate of the dyadic cubes: every subcube two levels below depth
`j` that meets the layer of depth `j + 2` lies in the layer of depth `j`, while the layer of depth
`j + 2` misses a ball around its centre.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.measure_boundaryLayer_two_mul_le`:
  `μ (boundaryLayer T k z (2 * n)) ≤ (1 - (max D 2)⁻⁴) ^ n * μ (cube T k z)`.
* `TauCeti.DyadicSystem.Construction.NetTree.measure_infEDist_compl_le`: if the measure of the
  layers of depth `2 * n` decays like `η ^ n` with `η = (δ ^ 2) ^ κ`, then the points of the cube
  within distance `t * δ ^ k` of the complement have measure at most
  `6 ^ κ * η⁻¹ * t ^ κ` times that of the cube.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem.Construction

/-- The contraction factor `1 - (max D 2)⁻⁴` of the boundary layers lies strictly between `0`
and `1`. -/
theorem one_sub_max_zpow_mem_Ioo (D : ℝ≥0) :
    1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ) ∈ Ioo (0 : ℝ) 1 := by
  have h2 : (2 : ℝ) ≤ ((max D 2 : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right D 2
  have hpos : (0 : ℝ) < ((max D 2 : ℝ≥0) : ℝ) := by linarith
  have hlt : ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ) < 1 :=
    zpow_lt_one_of_neg₀ (by linarith) (by norm_num)
  exact ⟨by linarith, by linarith [zpow_pos hpos (-4 : ℤ)]⟩

namespace NetTree

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- The boundary layer of `cube T k z` at depth `j`: the points of the cube at distance less than
`δ ^ (k + j) / 6` from its complement. -/
noncomputable def boundaryLayer (T : NetTree X δ) (k : ℤ) (z : X) (j : ℕ) : Set X :=
  cube T k z ∩ thickening ((1 / 6) * δ ^ (k + (j : ℤ))) (cube T k z)ᶜ

/-- A point lies in the boundary layer of depth `j` if and only if it lies in the cube and in the
`δ ^ (k + j) / 6`-thickening of the complement of the cube. -/
theorem mem_boundaryLayer_iff (T : NetTree X δ) (k : ℤ) (z : X) (j : ℕ) (x : X) :
    x ∈ boundaryLayer T k z j ↔
      x ∈ cube T k z ∧ x ∈ thickening ((1 / 6) * δ ^ (k + (j : ℤ))) (cube T k z)ᶜ :=
  Iff.rfl

/-- The ball of radius `δ ^ (k + j) / 6` around the centre of a subcube of level `k + j` misses
the layer of depth `j`. -/
private theorem disjoint_ball_boundaryLayer (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7) {k : ℤ} {z w : X}
    {j : ℕ} (hw : w ∈ centers T (k + j)) (hsub : cube T (k + j) w ⊆ cube T k z) :
    Disjoint (ball w ((1 / 6) * δ ^ (k + (j : ℤ)))) (boundaryLayer T k z j) := by
  refine Set.disjoint_left.2 fun u hu hlayer ↦ ?_
  obtain ⟨y, hy, huy⟩ := mem_thickening_iff.1 ((mem_boundaryLayer_iff T k z j u).1 hlayer).2
  refine hy (hsub (ball_subset_cube T hδ₇ hw (mem_ball.2 ?_)))
  linarith [dist_triangle y u w, dist_comm y u, mem_ball.1 hu]

/-- A subcube of level `k + (j + 2)` that meets the layer of depth `j + 2` lies in the layer of
depth `j`. -/
private theorem subcube_subset_boundaryLayer (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7) {k : ℤ} {z w : X}
    {j : ℕ} (hsub : cube T (k + (j + 2 : ℕ)) w ⊆ cube T k z)
    (hmeet : (cube T (k + (j + 2 : ℕ)) w ∩ boundaryLayer T k z (j + 2)).Nonempty) :
    cube T (k + (j + 2 : ℕ)) w ⊆ boundaryLayer T k z j := by
  obtain ⟨x, hxQ, hx⟩ := hmeet
  obtain ⟨y, hyc, hxy⟩ := mem_thickening_iff.1 ((mem_boundaryLayer_iff T k z _ x).1 hx).2
  have hδ₀ : 0 < δ := delta_pos T w
  have hpow : δ ^ (k + ((j + 2 : ℕ) : ℤ)) ≤ (1 / 49) * δ ^ (k + (j : ℤ)) := by
    rw [show k + ((j + 2 : ℕ) : ℤ) = 2 + (k + (j : ℤ)) by omega, zpow_add₀ hδ₀.ne', zpow_ofNat]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hδ₀.le hδ₇ 2).trans_eq (by norm_num)) (zpow_nonneg hδ₀.le _)
  intro u huQ
  refine (mem_boundaryLayer_iff T k z j u).2 ⟨hsub huQ, mem_thickening_iff.2 ⟨y, hyc, ?_⟩⟩
  have h1 := mem_ball.1 (cube_subset_ball T (by linarith) _ w huQ)
  have h2 := mem_ball.1 (cube_subset_ball T (by linarith) _ w hxQ)
  linarith [dist_triangle u w x, dist_comm x w, dist_triangle u x y,
    zpow_pos hδ₀ (k + (j : ℤ))]

/-- Removing the inner ball `ball w ((1 / 6) * δ ^ l)` from `cube T l w` reduces its measure
by at least a factor `1 - (max D 2)⁻⁴`. -/
private theorem measure_cube_diff_ball_le (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7) [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {l : ℤ} {w : X} :
    μ (cube T l w \ ball w ((1 / 6) * δ ^ l)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) := by
  by_cases hne : (cube T l w).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, empty_sdiff, measure_empty]
    exact bot_le
  obtain ⟨x, hx⟩ := hne
  have hw : w ∈ centers T l := T.mem_centers_of_mem_cube hx
  have hpos : 0 < δ ^ l := zpow_pos (delta_pos T w) l
  have hcube : cube T l w ⊆ ball w (2 * δ ^ l) := cube_subset_ball T (by linarith) l w
  set D' : ℝ≥0 := max D 2
  have hD' : IsDoubling μ D' := hD.mono (le_max_left D 2)
  have hD'pos : (0 : ℝ) < D' := by
    have : (2 : ℝ) ≤ D' := by exact_mod_cast le_max_right D 2
    linarith
  set r := (1 / 6) * δ ^ l
  have hball_sub : ball w r ⊆ cube T l w :=
    (ball_subset_ball (by dsimp only [r]; linarith)).trans
      (ball_subset_cube T hδ₇ hw)
  have hle : 2 * δ ^ l ≤ 2 ^ 4 * r := by dsimp only [r]; linarith
  have hdoub : μ (cube T l w) ≤ (D' : ℝ≥0∞) ^ 4 * μ (ball w r) :=
    calc μ (cube T l w) ≤ μ (ball w (2 ^ 4 * r)) :=
          measure_mono (hcube.trans (ball_subset_ball hle))
      _ ≤ (D' : ℝ≥0∞) ^ 4 * μ (ball w r) := hD'.measure_ball_two_pow_mul_le w r 4
  have hfin : μ (cube T l w) ≠ ∞ :=
    ne_top_of_le_ne_top (hD'.measure_ball_ne_top w _) (measure_mono hcube)
  rw [measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet
    (ne_top_of_le_ne_top hfin (measure_mono hball_sub))]
  have hlb : ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) ≤ μ (ball w r) := by
    have hD'0 : (D' : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NNReal.coe_pos.1 hD'pos).ne'
    have hofReal : ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) = ((D' : ℝ≥0∞) ^ 4)⁻¹ := by
      rw [zpow_neg, zpow_ofNat, ENNReal.ofReal_inv_of_pos (pow_pos hD'pos 4),
        ENNReal.ofReal_pow hD'pos.le, ENNReal.ofReal_coe_nnreal]
    rw [hofReal]
    exact (ENNReal.inv_mul_le_iff (pow_ne_zero 4 hD'0) (ENNReal.pow_ne_top ENNReal.coe_ne_top)).2
      hdoub
  have hsum : ENNReal.ofReal (1 - (D' : ℝ) ^ (-4 : ℤ)) +
      ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) = 1 := by
    rw [← ENNReal.ofReal_add (one_sub_max_zpow_mem_Ioo D).1.le (zpow_nonneg hD'pos.le _),
      sub_add_cancel, ENNReal.ofReal_one]
  refine tsub_le_iff_right.2 ?_
  calc μ (cube T l w)
      = ENNReal.ofReal (1 - (D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) +
          ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) := by
          rw [← add_mul, hsum, one_mul]
    _ ≤ ENNReal.ofReal (1 - (D' : ℝ) ^ (-4 : ℤ)) * μ (cube T l w) + μ (ball w r) :=
        add_le_add le_rfl hlb

/-- Going down two levels contracts the measure of the boundary layers. -/
private theorem measure_boundaryLayer_add_two_le (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {k : ℤ} {z : X} (j : ℕ) :
    μ (boundaryLayer T k z (j + 2)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) * μ (boundaryLayer T k z j) := by
  set l : ℤ := k + ((j + 2 : ℕ) : ℤ)
  set η : ℝ := 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)
  set W : Set X := {w ∈ centers T l |
    cube T l w ⊆ cube T k z ∧ (cube T l w ∩ boundaryLayer T k z (j + 2)).Nonempty}
  have hW_count : W.Countable := (countable_centers T l).mono fun _ h ↦ h.1
  have hcov :
      boundaryLayer T k z (j + 2) ⊆ ⋃ w ∈ W, cube T l w \ ball w ((1 / 6) * δ ^ l) := by
    intro x hx
    obtain ⟨w, hxw⟩ := mem_iUnion.1 ((iUnion_cube T (by linarith) l).ge (mem_univ x))
    have hsub_anc : cube T l w.val ⊆ cube T k (ancestor T k (j + 2) w.val) :=
      cube_subset_ancestor T hδ₇ k (j + 2) w.val
    have heq : ancestor T k (j + 2) w.val = z := by
      by_contra hne
      exact Set.disjoint_left.1
        ((pairwise_subtype_iff_pairwise_set (centers T k)
            (Function.onFun Disjoint (cube T k))).1 (pairwiseDisjoint_cube T k)
          (ancestor_mem T k _ w.property) (T.mem_centers_of_mem_cube hx.1) hne)
        (hsub_anc hxw) hx.1
    have hsub : cube T l w.val ⊆ cube T k z := heq ▸ hsub_anc
    exact mem_biUnion ⟨w.property, hsub, ⟨x, hxw, hx⟩⟩
      ⟨hxw, Set.disjoint_right.1 (disjoint_ball_boundaryLayer T hδ₇ w.property hsub) hx⟩
  have hdisj : W.PairwiseDisjoint (cube T l) :=
    Set.PairwiseDisjoint.subset ((pairwise_subtype_iff_pairwise_set (centers T l)
      (Function.onFun Disjoint (cube T l))).1 (pairwiseDisjoint_cube T l)) fun _ h ↦ h.1
  have hW_sub : (⋃ w ∈ W, cube T l w) ⊆ boundaryLayer T k z j :=
    iUnion₂_subset fun _ hw ↦ subcube_subset_boundaryLayer T hδ₇ hw.2.1 hw.2.2
  have : Countable W := hW_count.to_subtype
  calc μ (boundaryLayer T k z (j + 2))
      ≤ μ (⋃ w ∈ W, cube T l w \ ball w ((1 / 6) * δ ^ l)) := measure_mono hcov
    _ ≤ ∑' w : W, μ (cube T l w.val \ ball w.val ((1 / 6) * δ ^ l)) := by
        rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
    _ ≤ ∑' w : W, ENNReal.ofReal η * μ (cube T l w.val) :=
        tsum_le_tsum fun w ↦ measure_cube_diff_ball_le T hδ₇ hD
    _ = ENNReal.ofReal η * ∑' w : W, μ (cube T l w.val) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal η * μ (⋃ w ∈ W, cube T l w) := by
        rw [measure_biUnion hW_count hdisj (fun _ _ ↦ measurableSet_cube T l _)]
    _ ≤ ENNReal.ofReal η * μ (boundaryLayer T k z j) := by gcongr

/-- **Decay of the boundary layers.** For `δ ≤ 1 / 7` and a locally finite doubling measure `μ`
with constant `D` on a space whose σ-algebra contains the open sets, the boundary layer of
`cube T k z` at depth `2 * n` has at most `(1 - (max D 2)⁻⁴) ^ n` times the measure of the cube. -/
theorem measure_boundaryLayer_two_mul_le (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7)
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {k : ℤ} {z : X} (n : ℕ) :
    μ (boundaryLayer T k z (2 * n)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) ^ n * μ (cube T k z) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact measure_mono fun x hx ↦ hx.1
  | succ n ih =>
    rw [mul_add, mul_one, pow_succ', mul_assoc]
    exact (measure_boundaryLayer_add_two_le T hδ₇ hD (2 * n)).trans (by gcongr)

/-- Let `δ < 1`. If the measure of the layers of depth `2 * n` of `cube T k z` is at most `η ^ n`
times that of the cube, with `η = (δ ^ 2) ^ κ` and `κ > 0`, then for `t > 0` the points of the cube
within distance `t * δ ^ k` of the complement have measure at most `6 ^ κ * η⁻¹ * t ^ κ` times that
of the cube. -/
theorem measure_infEDist_compl_le (T : NetTree X δ) (hδ₁ : δ < 1) [MeasurableSpace X]
    {μ : Measure X} {k : ℤ} {z : X} {η κ : ℝ} (hκ : 0 < κ) (hη : (δ ^ 2) ^ κ = η)
    (hlayer : ∀ n : ℕ, μ (boundaryLayer T k z (2 * n)) ≤ ENNReal.ofReal η ^ n * μ (cube T k z))
    {t : ℝ} (ht : 0 < t) :
    μ {x ∈ cube T k z | infEDist x (cube T k z)ᶜ ≤ ENNReal.ofReal (t * δ ^ k)} ≤
      ENNReal.ofReal (6 ^ κ * η⁻¹ * t ^ κ) * μ (cube T k z) := by
  have hδ₀ : 0 < δ := delta_pos T z
  have hsq_lt : δ ^ 2 < 1 := pow_lt_one₀ hδ₀.le hδ₁ two_ne_zero
  have hη_pos : 0 < η := hη ▸ Real.rpow_pos_of_pos (pow_pos hδ₀ 2) κ
  have hη_lt : η < 1 := hη ▸ Real.rpow_lt_one (sq_nonneg δ) hsq_lt hκ
  rw [show (6 : ℝ) ^ κ * η⁻¹ * t ^ κ = (6 * t) ^ κ * η⁻¹ by
    rw [Real.mul_rpow (by norm_num) ht.le]; ring]
  rcases le_or_gt 1 (6 * t) with h6 | h6
  · refine (measure_mono (sep_subset _ _)).trans (le_mul_of_one_le_left bot_le ?_)
    exact ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow h6 hκ.le) ((one_le_inv₀ hη_pos).2 hη_lt.le))
  · obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (p := fun n : ℕ ↦ (δ ^ 2) ^ n ≤ 6 * t) (by simpa using h6)
      ((exists_pow_lt_of_lt_one (by positivity : 0 < 6 * t) hsq_lt).imp fun _ h ↦ h.le)
    have hlt : t * δ ^ k < (1 / 6) * δ ^ (k + ((2 * n : ℕ) : ℤ)) := by
      rw [zpow_add₀ hδ₀.ne', zpow_natCast, pow_mul, mul_comm (δ ^ k), ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by linarith [not_le.1 hn]) (zpow_pos hδ₀ k)
    have hsub : {x ∈ cube T k z | infEDist x (cube T k z)ᶜ ≤ ENNReal.ofReal (t * δ ^ k)} ⊆
        boundaryLayer T k z (2 * n) := fun x hx ↦
      (mem_boundaryLayer_iff T k z _ x).2 ⟨hx.1, cthickening_subset_thickening'
        (by positivity) hlt _ (mem_cthickening_iff.2 hx.2)⟩
    have hpow_le : η ^ n ≤ (6 * t) ^ κ * η⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hη_pos, ← pow_succ]
      calc η ^ (n + 1) = ((δ ^ 2) ^ (n + 1)) ^ κ := by
            rw [← hη, Real.rpow_pow_comm (sq_nonneg δ)]
        _ ≤ (6 * t) ^ κ := Real.rpow_le_rpow (by positivity) hn' hκ.le
    refine (measure_mono hsub).trans ((hlayer n).trans ?_)
    rw [← ENNReal.ofReal_pow hη_pos.le]
    gcongr

end NetTree

end TauCeti.DyadicSystem.Construction
