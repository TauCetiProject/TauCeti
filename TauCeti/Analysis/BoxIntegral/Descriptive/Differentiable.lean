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

Differentiability is not needed: bounded difference quotients suffice, that is, finite upper and
lower derivates. It is enough that `F` is continuous on `E` and that, at every point `x` of `E`
outside a countable set, `F y - F x = O(y - x)` as `y → x` inside some order-connected set
`J ⊇ E`.

## Main results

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
