/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation

/-!
# Differentiable functions are ACG*

A function `F : ℝ → ℝ` continuous on `[a, b]` and differentiable at every point of `(a, b)` outside
a countable set is generalized absolutely continuous in the restricted sense (ACG*) on `[a, b]`.
Such a function need not be absolutely continuous, as `x² sin (x⁻²)` on `[0, 1]` shows.

Only finite upper derivates are used: it suffices that `F` is continuous on `E` and that, at every
point `x` of `E` outside a countable set, `F y - F x = O(y - x)` as `y → x` inside some
order-connected set `J ⊇ E`.

## Main results

* `TauCeti.AbsContStarOn.of_ediam_le`: `F` is AC* on `E` if its oscillation on every interval
  `[c, d]` with endpoints in `E` is at most `K (d - c)`.
* `Set.Subsingleton.absContStarOn`: every function is AC* on a set with at most one point.
* `TauCeti.IsACGStarOn.of_subset_iUnion`: a function continuous on `E` is ACG* on `E` if countably
  many sets on which it is AC* cover `E`.
* `TauCeti.isACGStarOn_of_isBigO_off_countable`: the statement for functions with
  `F y - F x = O(y - x)` off a countable set.
* `TauCeti.isACGStarOn_of_differentiableWithinAt_off_countable`: the statement for functions
  differentiable within an order-connected set off a countable set.
* `TauCeti.isACGStarOn_of_differentiableAt_off_countable`: the statement on `[a, b]`.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, CRM Monograph Series 5, AMS 1994,
  Chapter V, p. 83.
-/

public section

namespace TauCeti

open Set Filter Topology Asymptotics
open scoped ENNReal NNReal

variable {F : ℝ → ℝ} {a b : ℝ} {E J s : Set ℝ}

/-- If the oscillation of `F` on every interval `[c, d]` with endpoints in `E` is at most
`K (d - c)`, then `F` is `AC*` on `E`. -/
theorem AbsContStarOn.of_ediam_le {K : ℝ≥0}
    (h : ∀ c ∈ E, ∀ d ∈ E, c ≤ d → Metric.ediam (F '' Icc c d) ≤ K * ENNReal.ofReal (d - c)) :
    AbsContStarOn F E := by
  intro ε hε
  have hK : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨ε / (K + 1), by positivity, fun p hp hlen ↦ ?_⟩
  have hnonneg : ∀ i ∈ Finset.range p.1, 0 ≤ (p.2 i).2 - (p.2 i).1 := fun i hi ↦
    sub_nonneg.2 (hp.1 i (Finset.mem_range.1 hi)).2.2
  calc ∑ i ∈ Finset.range p.1, Metric.ediam (F '' Icc (p.2 i).1 (p.2 i).2)
      ≤ ∑ i ∈ Finset.range p.1, K * ENNReal.ofReal ((p.2 i).2 - (p.2 i).1) :=
        Finset.sum_le_sum fun i hi ↦
          have hi' := hp.1 i (Finset.mem_range.1 hi)
          h _ hi'.1 _ hi'.2.1 hi'.2.2
    _ = ENNReal.ofReal (K * ∑ i ∈ Finset.range p.1, ((p.2 i).2 - (p.2 i).1)) := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg hnonneg,
          ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        rw [lt_div_iff₀ hK] at hlen
        linarith [Finset.sum_nonneg hnonneg]

/-- Every function is `AC*` on a set with at most one point. -/
theorem _root_.Set.Subsingleton.absContStarOn (hE : E.Subsingleton) : AbsContStarOn F E :=
  .of_ediam_le (K := 0) fun c hc d hd _ ↦ by simp [hE hc hd]

/-- A function continuous on `E` is `ACG*` on `E` if `E` is covered by countably many sets on each
of which it is `AC*`. -/
theorem IsACGStarOn.of_subset_iUnion {ι : Type*} [Countable ι] {S : ι → Set ℝ}
    (hc : ContinuousOn F E) (hE : E ⊆ ⋃ i, S i) (hS : ∀ i, AbsContStarOn F (S i)) :
    IsACGStarOn F E := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iUnion_of_empty, subset_empty_iff] at hE
    exact (hE ▸ subsingleton_empty : E.Subsingleton).absContStarOn.isACGStarOn hc
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine ⟨hc, fun n ↦ S (e n) ∩ E, ?_, fun n ↦ (hS _).mono inter_subset_left⟩
  rw [← iUnion_inter, he.iUnion_comp S, inter_eq_right.2 hE]

/-- If `F` is continuous on `E` and `F y - F x = O(y - x)` as `y → x` in an order-connected set
`J ⊇ E`, for every `x ∈ E` outside a countable set, then `F` is `ACG*` on `E`. -/
theorem isACGStarOn_of_isBigO_off_countable (hs : s.Countable) (hJ : J.OrdConnected)
    (hEJ : E ⊆ J) (hc : ContinuousOn F E)
    (hO : ∀ x ∈ E \ s, (fun y ↦ F y - F x) =O[𝓝[J] x] fun y ↦ y - x) : IsACGStarOn F E := by
  have := hs.to_subtype
  -- `T (n, k)`: the points `x` of `E ∩ [k / (n + 1), (k + 1) / (n + 1))` with
  -- `|F y - F x| ≤ n |y - x|` for the `y ∈ J` at distance `< 1 / (n + 1)`.
  let T : ℕ × ℤ → Set ℝ := fun q ↦ {x ∈ E | ⌊x * (q.1 + 1)⌋ = q.2 ∧
    ∀ y ∈ J, |y - x| * (q.1 + 1) < 1 → |F y - F x| ≤ q.1 * |y - x|}
  refine .of_subset_iUnion (S := Sum.elim T fun x : s ↦ {(x : ℝ)}) hc (fun x hx ↦ ?_) ?_
  · by_cases hxs : x ∈ s
    · exact mem_iUnion.2 ⟨.inr ⟨x, hxs⟩, rfl⟩
    obtain ⟨C, hC⟩ := (hO x ⟨hx, hxs⟩).bound
    obtain ⟨r, hr, hC⟩ := Metric.mem_nhdsWithin_iff.1 hC
    obtain ⟨n, hn⟩ := exists_nat_gt (max C r⁻¹)
    refine mem_iUnion.2 ⟨.inl (n, ⌊x * (n + 1)⌋), hx, rfl, fun y hy hyx ↦ ?_⟩
    have hyr : |y - x| < r := by
      have hn' : 1 < r * n := (inv_lt_iff_one_lt_mul₀' hr).1 ((le_max_right _ _).trans_lt hn)
      have hn0 : 0 < (n : ℝ) + 1 := by positivity
      exact lt_of_mul_lt_mul_right (by linarith) hn0.le
    exact (hC ⟨by rwa [Metric.mem_ball, Real.dist_eq], hy⟩).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hn.le) (abs_nonneg _))
  · rintro (⟨n, k⟩ | x)
    · refine .of_ediam_le (K := 2 * n) fun c hc d hd _ ↦ ?_
      have hn0 : 0 < (n : ℝ) + 1 := by positivity
      have hdc : (d - c) * (n + 1) < 1 := by
        have h := Int.abs_sub_lt_one_of_floor_eq_floor (hd.2.1.trans hc.2.1.symm)
        rw [sub_mul]
        exact (le_abs_self _).trans_lt h
      -- On `[c, d]` the values stay within `n (d - c)` of `F c`.
      have hsub : F '' Icc c d ⊆ Metric.closedBall (F c) (n * (d - c)) := by
        rintro _ ⟨y, hy, rfl⟩
        have hyc : |y - c| ≤ d - c := by
          rw [abs_of_nonneg (sub_nonneg.2 hy.1)]
          linarith [hy.2]
        exact (hc.2.2 y (hJ.out (hEJ hc.1) (hEJ hd.1) hy)
          ((mul_le_mul_of_nonneg_right hyc hn0.le).trans_lt hdc)).trans (by gcongr)
      refine (Metric.ediam_mono hsub).trans (Metric.ediam_closedBall_le.trans_eq ?_)
      rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.coe_mul, mul_assoc,
        ENNReal.coe_ofNat, ENNReal.coe_natCast]
    · exact subsingleton_singleton.absContStarOn

/-- If `F` is continuous on an order-connected set `E` and differentiable within `E` at every point
of `E` outside a countable set, then `F` is `ACG*` on `E`. -/
theorem isACGStarOn_of_differentiableWithinAt_off_countable (hs : s.Countable)
    (hE : E.OrdConnected) (hc : ContinuousOn F E)
    (hd : ∀ x ∈ E \ s, DifferentiableWithinAt ℝ F E x) : IsACGStarOn F E :=
  isACGStarOn_of_isBigO_off_countable hs hE Subset.rfl hc fun x hx ↦ (hd x hx).isBigO_sub

/-- **Differentiable functions are `ACG*`.** A function continuous on `[a, b]` and differentiable at
every point of `(a, b)` outside a countable set is `ACG*` on `[a, b]`. -/
theorem isACGStarOn_of_differentiableAt_off_countable (hs : s.Countable)
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ x ∈ Ioo a b \ s, DifferentiableAt ℝ F x) :
    IsACGStarOn F (Icc a b) := by
  refine isACGStarOn_of_differentiableWithinAt_off_countable (s := s ∪ {a, b})
    (hs.union (toFinite _).countable) ordConnected_Icc hc fun x ⟨hx, hxs⟩ ↦ ?_
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hxs
  exact (hd x ⟨⟨hx.1.lt_of_ne' hxs.2.1, hx.2.lt_of_ne hxs.2.2⟩, hxs.1⟩).differentiableWithinAt

end TauCeti
