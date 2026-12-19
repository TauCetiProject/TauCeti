/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Fourier.Wirtinger
public import TauCeti.NumericalAnalysis.Galerkin.AubinNitsche
import Mathlib.Order.Interval.Set.Union
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Constructive projection error constants

Computer-assisted existence proofs for boundary value problems need explicit constants in the
error bounds of the projection onto a finite-dimensional subspace. This file brings together the
abstract duality bound and the constant `h / π` of piecewise linear interpolation on a uniform
partition of an interval.

**Constructive Aubin–Nitsche bounds.** Let `J : X → Y` be a continuous linear map of real inner
product spaces and `A : D → Y` a map of a subspace `D` of `X` onto `Y` with
`⟪u, v⟫ = ⟪A u, J v⟫` for `u ∈ D` and `v ∈ X`. If the orthogonal projection `P` onto a subspace of
`X` satisfies `‖v - P v‖ ≤ C ‖A v‖` on `D` for some `C ≥ 0`, then
`‖J (v - P v)‖ ≤ C ‖v - P v‖` on `X` and `‖J (v - P v)‖ ≤ C² ‖A v‖` on `D`. This is the abstract
Aubin–Nitsche lemma for the inner product of `X` as the bilinear form: the dual problem with data
`g` is solved by the `z ∈ D` with `A z = g`.

**Wirtinger's inequality with zero end values.** A function that vanishes at both ends of
`[a, b]` and is of class `C¹` satisfies `∫ e² ≤ ((b - a) / π)² ∫ e'²`.

**The constant `h / π`.** For `u` of class `C²` on `[a, b]` and the piecewise linear interpolant
`I_h u` at the nodes of the uniform partition into `N > 0` cells, of width `h = (b - a) / N`, the
derivative of the error satisfies `‖(u - I_h u)'‖ ≤ (h / π) ‖u''‖` in `L²(a, b)`. On a cell the
derivative of the interpolant is the slope of `u` between the two nodes, so the left side is
written as a sum of integrals over the cells. On each cell the error `e` vanishes at both ends,
`∫ e'² = -∫ e u''` by integration by parts, and Wirtinger's inequality bounds `∫ e²`.
For `N = 0`, the summed bounds reduce to a trivial empty-sum inequality.

## Main definitions

* `TauCeti.uniformNode a b N k`: the node `a + k (b - a) / N` of the uniform partition.

## Main results

* `ContinuousLinearMap.norm_map_sub_starProjection_le`,
  `ContinuousLinearMap.norm_map_sub_starProjection_le_sq_mul`: the constructive
  Aubin–Nitsche bounds.
* `TauCeti.integral_sq_le_of_eq_zero_of_hasDerivAt`, `TauCeti.integral_sq_le_of_eq_zero`:
  Wirtinger's inequality with the constant `(b - a) / π` for functions vanishing at both ends.
* `TauCeti.integral_sq_le_of_hasDerivWithinAt_of_eq_zero`: `∫ e'² ≤ ((d - c) / π)² ∫ e''²`
  for `e` vanishing at both ends of `[c, d]`.
* `TauCeti.integral_sq_sub_slope_le_of_hasDerivWithinAt`: on one interval, the derivative minus the
  slope of the chord is bounded in `L²` by `(d - c) / π` times the second derivative.
* `TauCeti.sum_integral_sq_sub_slope_le_of_hasDerivWithinAt`,
  `TauCeti.sum_integral_sq_deriv_sub_slope_le`: the constant `h / π` for piecewise linear
  interpolation on a uniform partition.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer Series in Computational Mathematics 53,
  Springer, 2019: (1.11), p. 5; (1.15), p. 6; Lemma 1.1, p. 7; Theorem 1.5, pp. 15–16.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped Real

namespace TauCeti

section Interpolation

/-- The node `a + k (b - a)/N` of the uniform partition of `[a, b]` into `N` cells. -/
noncomputable def uniformNode (a b : ℝ) (N k : ℕ) : ℝ := a + k * ((b - a) / N)

variable {a b : ℝ} {N k : ℕ}

/-- The node of index `k` is `a + k (b - a) / N`. -/
theorem uniformNode_def (a b : ℝ) (N k : ℕ) : uniformNode a b N k = a + k * ((b - a) / N) :=
  (rfl)

/-- The node of index `0` is the left end. -/
@[simp]
theorem uniformNode_zero (a b : ℝ) (N : ℕ) : uniformNode a b N 0 = a := by
  simp [uniformNode_def]

/-- The node of index `N` is the right end. -/
@[simp]
theorem uniformNode_self (a b : ℝ) (hN : N ≠ 0) : uniformNode a b N N = b := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [uniformNode_def, mul_div_cancel₀ _ hN', add_sub_cancel]

/-- Consecutive nodes differ by the cell width `(b - a) / N`. -/
theorem uniformNode_succ (a b : ℝ) (N k : ℕ) :
    uniformNode a b N (k + 1) = uniformNode a b N k + (b - a) / N := by
  simp only [uniformNode_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Every cell of the uniform partition has width `(b - a) / N`. -/
@[simp]
theorem uniformNode_succ_sub (a b : ℝ) (N k : ℕ) :
    uniformNode a b N (k + 1) - uniformNode a b N k = (b - a) / N := by
  rw [uniformNode_succ, add_sub_cancel_left]

/-- The nodes of the uniform partition of `[a, b]` with `a ≤ b` increase with the index. -/
theorem uniformNode_monotone (hab : a ≤ b) (N : ℕ) : Monotone (uniformNode a b N) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [uniformNode_succ]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hab) N.cast_nonneg)

/-- No node of the uniform partition of `[a, b]` lies to the left of `a`. -/
theorem le_uniformNode (hab : a ≤ b) (N k : ℕ) : a ≤ uniformNode a b N k :=
  (uniformNode_zero a b N).symm.trans_le (uniformNode_monotone hab N k.zero_le)

/-- The nodes of index at most `N` of the uniform partition of `[a, b]` lie in `[a, b]`. -/
theorem uniformNode_le (hab : a ≤ b) (hk : k ≤ N) : uniformNode a b N k ≤ b := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [uniformNode_def] using hab
  · exact (uniformNode_monotone hab N hk).trans_eq (uniformNode_self a b hN.ne')

/-- Every point of `[a, b]` lies in one of the closed cells of the uniform partition of `[a, b]`
into `N ≠ 0` cells. -/
theorem exists_lt_mem_Icc_uniformNode (hN : N ≠ 0) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ k < N, t ∈ Icc (uniformNode a b N k) (uniformNode a b N (k + 1)) := by
  have hab : a ≤ b := ht.1.trans ht.2
  rcases ht.1.eq_or_lt with hat | hat
  · exact ⟨0, Nat.pos_of_ne_zero hN, (uniformNode_zero a b N).le.trans ht.1,
      hat.ge.trans (le_uniformNode hab N _)⟩
  · have h := Ioc_subset_biUnion_Ioc N (uniformNode a b N)
      (by rw [uniformNode_zero, uniformNode_self a b hN]; exact ⟨hat, ht.2⟩)
    simp only [mem_iUnion, Finset.mem_range, exists_prop] at h
    obtain ⟨k, hk, hkt⟩ := h
    exact ⟨k, hk, Ioc_subset_Icc_self hkt⟩

/-- **The interpolation error of the derivative on one cell.** Let `u` have derivative `u'` and
`u'` derivative `u''` on `[c, d]`, with `u''` square integrable. Then the derivative minus the
slope of the chord of `u` over `[c, d]`, which is the derivative of `u` minus its linear
interpolant at `c` and `d`, satisfies `∫ (u' - slope)² ≤ ((d - c) / π)² ∫ u''²`. -/
theorem integral_sq_sub_slope_le_of_hasDerivWithinAt {c d : ℝ} (hcd : c ≤ d) {u u' u'' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc c d, HasDerivWithinAt u (u' x) (Icc c d) x)
    (hd' : ∀ x ∈ Icc c d, HasDerivWithinAt u' (u'' x) (Icc c d) x)
    (hu'' : MemLp u'' 2 (volume.restrict (Ioc c d))) :
    ∫ x in c..d, (u' x - (u d - u c) / (d - c)) ^ 2 ≤
      ((d - c) / π) ^ 2 * ∫ x in c..d, u'' x ^ 2 := by
  rcases hcd.eq_or_lt with rfl | hcd
  · simp
  -- The error `e x = u x - u c - s (x - c)` of linear interpolation vanishes at both ends.
  refine integral_sq_le_of_hasDerivWithinAt_of_eq_zero hcd.le
    (e := fun x ↦ u x - u c - (u d - u c) / (d - c) * (x - c)) (fun x hx ↦ ?_)
    (fun x hx ↦ (hd' x hx).sub_const _) hu'' (by simp) ?_
  · simpa only [mul_one] using ((hd x hx).sub_const (u c)).fun_sub
      ((((hasDerivAt_id' x).hasDerivWithinAt).sub_const c).const_mul ((u d - u c) / (d - c)))
  · rw [div_mul_cancel₀ _ (sub_pos.2 hcd).ne', sub_self]

/-- **The constant `h / π` for piecewise linear interpolation**, for a function `u` with
derivative `u'` and second derivative `u''` on `[a, b]`, with `u''` square integrable: with
`h = (b - a) / N`, the derivative of `u - I_h u` is bounded in `L²(a, b)` by `(h / π) ‖u''‖`,
written cell by cell for `N > 0`. For `N = 0`, this is a trivial empty-sum inequality. -/
theorem sum_integral_sq_sub_slope_le_of_hasDerivWithinAt (hab : a ≤ b) (N : ℕ)
    {u u' u'' : ℝ → ℝ} (hd : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
    (hd' : ∀ x ∈ Icc a b, HasDerivWithinAt u' (u'' x) (Icc a b) x)
    (hu'' : MemLp u'' 2 (volume.restrict (Ioc a b))) :
    ∑ k ∈ Finset.range N, ∫ x in uniformNode a b N k..uniformNode a b N (k + 1),
        (u' x - (u (uniformNode a b N (k + 1)) - u (uniformNode a b N k)) /
          ((b - a) / N)) ^ 2 ≤
      ((b - a) / N / π) ^ 2 * ∫ x in a..b, u'' x ^ 2 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hcell : ∀ k ∈ Finset.range N,
      ∫ x in uniformNode a b N k..uniformNode a b N (k + 1),
        (u' x - (u (uniformNode a b N (k + 1)) - u (uniformNode a b N k)) /
          ((b - a) / N)) ^ 2 ≤
      ((b - a) / N / π) ^ 2 * ∫ x in uniformNode a b N k..uniformNode a b N (k + 1),
        u'' x ^ 2 := fun k hk ↦ by
    have hk' : k + 1 ≤ N := Finset.mem_range.1 hk
    have hIcc : Icc (uniformNode a b N k) (uniformNode a b N (k + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (le_uniformNode hab N k) (uniformNode_le hab hk')
    have h := integral_sq_sub_slope_le_of_hasDerivWithinAt (uniformNode_monotone hab N k.le_succ)
      (fun x hx ↦ (hd x (hIcc hx)).mono hIcc) (fun x hx ↦ (hd' x (hIcc hx)).mono hIcc)
      (hu''.mono_measure (Measure.restrict_mono
        (Ioc_subset_Ioc (le_uniformNode hab N k) (uniformNode_le hab hk')) le_rfl))
    rwa [uniformNode_succ_sub] at h
  refine (Finset.sum_le_sum hcell).trans_eq ?_
  rw [← Finset.mul_sum, sum_integral_adjacent_intervals fun k hk ↦ ?_, uniformNode_zero,
    uniformNode_self a b hN.ne']
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hu''.integrable_sq).mono_set
    (by
      rw [uIcc_of_le hab, uIcc_of_le (uniformNode_monotone hab N k.le_succ)]
      exact Icc_subset_Icc (le_uniformNode hab N k) (uniformNode_le hab hk))

/-- **The constant `h / π` for piecewise linear interpolation.** For `u` of class `C²` on `[a, b]`
and the uniform partition with `h = (b - a) / N`, the derivative of `u - I_h u` satisfies
`‖(u - I_h u)'‖ ≤ (h / π) ‖u''‖` in `L²(a, b)`, written cell by cell for `N > 0`.
For `N = 0`, this is a trivial empty-sum inequality. -/
theorem sum_integral_sq_deriv_sub_slope_le (hab : a ≤ b) (N : ℕ) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc a b)) :
    ∑ k ∈ Finset.range N, ∫ x in uniformNode a b N k..uniformNode a b N (k + 1),
        (deriv u x - (u (uniformNode a b N (k + 1)) - u (uniformNode a b N k)) /
          ((b - a) / N)) ^ 2 ≤
      ((b - a) / N / π) ^ 2 * ∫ x in a..b, deriv (deriv u) x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp [uniformNode_def]
  have hU' : ContDiffOn ℝ 1 (derivWithin u (Icc a b)) (Icc a b) :=
    hu.derivWithin (uniqueDiffOn_Icc hab') (by norm_num)
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt u (derivWithin u (Icc a b) x) (Icc a b) x :=
    fun x hx ↦ (hu.differentiableOn two_ne_zero x hx).hasDerivWithinAt
  have hd' : ∀ x ∈ Icc a b, HasDerivWithinAt (derivWithin u (Icc a b))
      (derivWithin (derivWithin u (Icc a b)) (Icc a b) x) (Icc a b) x :=
    fun x hx ↦ (hU'.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have h₁ : EqOn (deriv u) (derivWithin u (Icc a b)) (Ioo a b) := fun x hx ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  have h₂ : EqOn (deriv (deriv u)) (derivWithin (derivWithin u (Icc a b)) (Icc a b))
      (Ioo a b) := fun x hx ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact (h₁.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq
  have h := sum_integral_sq_sub_slope_le_of_hasDerivWithinAt hab N hd hd'
    ((hU'.continuousOn_derivWithin (uniqueDiffOn_Icc hab') le_rfl
      ).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2)
  rw [integral_congr_Ioo_of_le hab (f := fun x ↦ deriv (deriv u) x ^ 2)
    (g := fun x ↦ derivWithin (derivWithin u (Icc a b)) (Icc a b) x ^ 2)
    fun x hx ↦ by simp only [h₂ hx]]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le h
  refine integral_congr_Ioo_of_le (uniformNode_monotone hab N k.le_succ) fun x hx ↦ ?_
  simp only [h₁ ⟨(le_uniformNode hab N k).trans_lt hx.1,
    hx.2.trans_le (uniformNode_le hab (Finset.mem_range.1 hk))⟩]

end Interpolation

end TauCeti
