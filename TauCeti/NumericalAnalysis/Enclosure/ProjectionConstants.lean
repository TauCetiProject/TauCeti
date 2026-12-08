/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Fourier.Wirtinger
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.NumericalAnalysis.Galerkin.AubinNitsche

/-!
# Constructive projection error constants

Computer-assisted existence proofs for boundary value problems need explicit constants in the
error bounds of the projection onto a finite-dimensional subspace. This file has the abstract
duality bound and the constant `h / π` of piecewise linear interpolation on a uniform partition
of an interval.

**Constructive Aubin–Nitsche bounds.** Let `J : X → Y` be a continuous linear map of real inner
product spaces and `A : D → Y` a map of a subspace `D` of `X` onto `Y` with
`⟪u, v⟫ = ⟪A u, J v⟫` for `u ∈ D` and `v ∈ X`. If the orthogonal projection `P` onto a subspace of
`X` satisfies `‖v - P v‖ ≤ C ‖A v‖` on `D`, then `‖J (v - P v)‖ ≤ C ‖v - P v‖` on `X` and
`‖J (v - P v)‖ ≤ C² ‖A v‖` on `D`. This is the abstract Aubin–Nitsche lemma for the inner product
of `X` as the bilinear form: the dual problem with data `g` is solved by the `z ∈ D` with
`A z = g`.

**Wirtinger's inequality with zero end values.** A function that vanishes at both ends of
`[a, b]` satisfies `∫ e² ≤ ((b - a) / π)² ∫ e'²`.

**The constant `h / π`.** For `u` of class `C²` on `[a, b]` and the piecewise linear interpolant
`I_h u` at the nodes of the uniform partition into `N` cells, of width `h = (b - a) / N`, the
derivative of the error satisfies `‖(u - I_h u)'‖ ≤ (h / π) ‖u''‖` in `L²(a, b)`. On a cell the
derivative of the interpolant is the slope of `u` between the two nodes, so the left side is
written as a sum of integrals over the cells. On each cell the error `e` vanishes at both ends,
`∫ e'² = -∫ e u''` by integration by parts, and Wirtinger's inequality bounds `∫ e²`.

## Main definitions

* `TauCeti.uniformNode a b N k`: the node `a + k (b - a) / N` of the uniform partition.

## Main results

* `TauCeti.norm_map_sub_starProjection_le`, `TauCeti.norm_map_sub_starProjection_le_sq_mul`: the
  constructive Aubin–Nitsche bounds.
* `TauCeti.integral_sq_le_of_eq_zero_of_hasDerivAt`, `TauCeti.integral_sq_le_of_eq_zero`:
  Wirtinger's inequality with the constant `(b - a) / π` for functions vanishing at both ends.
* `TauCeti.integral_sq_deriv_le_of_eq_zero`: `∫ e'² ≤ ((d - c) / π)² ∫ e''²` for `e` vanishing at
  both ends of `[c, d]`.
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

section AubinNitsche

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y]

/-- **Constructive Aubin–Nitsche bound.** Let `J : X → Y` be continuous linear between real inner
product spaces, `A : D → Y` linear and onto with `⟪u, v⟫ = ⟪A u, J v⟫` for `u ∈ D`, `v ∈ X`, and
let `P` be the orthogonal projection onto a subspace `V` with `‖v - P v‖ ≤ C ‖A v‖` on `D` and
`C ≥ 0`. Then `‖J (v - P v)‖ ≤ C ‖v - P v‖` for every `v ∈ X`. -/
theorem norm_map_sub_starProjection_le (J : X →L[ℝ] Y) (D : Submodule ℝ X) (A : D →ₗ[ℝ] Y)
    (hA : Function.Surjective A) (hAJ : ∀ (u : D) (v : X), inner ℝ (u : X) v = inner ℝ (A u) (J v))
    (V : Submodule ℝ X) [V.HasOrthogonalProjection] {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v : D, ‖(v : X) - V.starProjection v‖ ≤ C * ‖A v‖) (v : X) :
    ‖J (v - V.starProjection v)‖ ≤ C * ‖v - V.starProjection v‖ := by
  have h := ContinuousLinearMap.norm_le_of_dualApproximation (innerSL ℝ) J V
    (e := v - V.starProjection v) (fun w ↦ ?_) hC fun g ↦ ?_
  · refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hC (norm_nonneg _)) (norm_innerSL_le ℝ)
  · rw [innerSL_apply_apply]
    exact V.starProjection_inner_eq_zero v w w.property
  · obtain ⟨z, rfl⟩ := hA g
    refine ⟨z, fun w ↦ ?_, ?_⟩
    · rw [innerSL_apply_apply, real_inner_comm, hAJ]
    · refine (Metric.infDist_le_dist_of_mem (V.starProjection_apply_mem (z : X))).trans ?_
      rw [dist_eq_norm]
      exact hP z

/-- **Constructive Aubin–Nitsche bound, squared constant.** In the setting of
`TauCeti.norm_map_sub_starProjection_le`, `‖J (v - P v)‖ ≤ C² ‖A v‖` for every `v ∈ D`. -/
theorem norm_map_sub_starProjection_le_sq_mul (J : X →L[ℝ] Y) (D : Submodule ℝ X)
    (A : D →ₗ[ℝ] Y) (hA : Function.Surjective A)
    (hAJ : ∀ (u : D) (v : X), inner ℝ (u : X) v = inner ℝ (A u) (J v))
    (V : Submodule ℝ X) [V.HasOrthogonalProjection] {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v : D, ‖(v : X) - V.starProjection v‖ ≤ C * ‖A v‖) (v : D) :
    ‖J ((v : X) - V.starProjection v)‖ ≤ C ^ 2 * ‖A v‖ :=
  calc ‖J ((v : X) - V.starProjection v)‖
    _ ≤ C * ‖(v : X) - V.starProjection v‖ := norm_map_sub_starProjection_le J D A hA hAJ V hC hP v
    _ ≤ C * (C * ‖A v‖) := by gcongr; exact hP v
    _ = C ^ 2 * ‖A v‖ := by ring

end AubinNitsche

section Wirtinger

variable {a b : ℝ}

/-- **Wirtinger's inequality with zero end values.** A continuous real function on `[a, b]` that
vanishes at `a` and `b` and has a square-integrable derivative `e'` on `(a, b)` satisfies
`∫ e² ≤ ((b - a) / π)² ∫ e'²`. -/
theorem integral_sq_le_of_eq_zero_of_hasDerivAt (hab : a ≤ b) {e e' : ℝ → ℝ}
    (he : ContinuousOn e (Icc a b)) (hee' : ∀ t ∈ Ioo a b, HasDerivAt e (e' t) t)
    (he' : MemLp e' 2 (volume.restrict (Ioc a b))) (ha : e a = 0) (hb : e b = 0) :
    ∫ x in a..b, e x ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ x in a..b, e' x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨m, hm, h⟩ := exists_mem_integral_norm_sub_sq_le (⊥ : Submodule ℝ ℝ) hab he hee' he'
    (by simp [ha]) (by simp [hb])
  rw [(Submodule.mem_bot ℝ).1 hm] at h
  simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using h

/-- **Wirtinger's inequality with the sharp constant.** A `C¹` function vanishing at both ends of
`[a, b]` has `∫ e² ≤ ((b - a) / π)² ∫ e'²`. -/
theorem integral_sq_le_of_eq_zero (hab : a ≤ b) {e : ℝ → ℝ}
    (he : ContDiffOn ℝ 1 e (Icc a b)) (ha : e a = 0) (hb : e b = 0) :
    ∫ x in a..b, e x ^ 2 ≤ ((b - a) / π) ^ 2 * ∫ x in a..b, deriv e x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hd : ∀ t ∈ Ioo a b, HasDerivAt e (deriv e t) t := fun t ht ↦
    ((he.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hc : ContinuousOn (derivWithin e (Icc a b)) (Icc a b) :=
    he.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have heq : EqOn (derivWithin e (Icc a b)) (deriv e) (Ioo a b) := fun t ht ↦
    (hd t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t (Ioo_subset_Icc_self ht)) ▸
      (hd t ht).deriv.symm
  have h := integral_sq_le_of_eq_zero_of_hasDerivAt hab.le he.continuousOn
    (fun t ht ↦ (heq ht).symm ▸ hd t ht)
    (hc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2)
    ha hb
  rwa [integral_congr_Ioo_of_le hab.le (f := fun x ↦ derivWithin e (Icc a b) x ^ 2)
    (g := fun x ↦ deriv e x ^ 2) fun t ht ↦ by simp only [heq ht]] at h

end Wirtinger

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
theorem uniformNode_self (a b : ℝ) (hN : N ≠ 0) : uniformNode a b N N = b := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [uniformNode_def, mul_div_cancel₀ _ hN', add_sub_cancel]

/-- Consecutive nodes differ by the cell width `(b - a) / N`. -/
theorem uniformNode_succ (a b : ℝ) (N k : ℕ) :
    uniformNode a b N (k + 1) = uniformNode a b N k + (b - a) / N := by
  simp only [uniformNode_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Every cell of the uniform partition has width `(b - a) / N`. -/
theorem uniformNode_succ_sub (a b : ℝ) (N k : ℕ) :
    uniformNode a b N (k + 1) - uniformNode a b N k = (b - a) / N := by
  rw [uniformNode_succ, add_sub_cancel_left]

/-- The nodes of the uniform partition of `[a, b]` with `a ≤ b` increase with the index. -/
theorem uniformNode_mono (hab : a ≤ b) (N : ℕ) : Monotone (uniformNode a b N) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [uniformNode_succ]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hab) N.cast_nonneg)

/-- No node of the uniform partition of `[a, b]` lies to the left of `a`. -/
theorem le_uniformNode (hab : a ≤ b) (N k : ℕ) : a ≤ uniformNode a b N k :=
  (uniformNode_zero a b N).symm.trans_le (uniformNode_mono hab N k.zero_le)

/-- The nodes of index at most `N` of the uniform partition of `[a, b]` lie in `[a, b]`. -/
theorem uniformNode_le (hab : a ≤ b) (hk : k ≤ N) : uniformNode a b N k ≤ b := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa [uniformNode_def] using hab
  · exact (uniformNode_mono hab N hk).trans_eq (uniformNode_self a b hN.ne')

/-- **The derivative of a function with zero end values is bounded by its second derivative.** Let
`e` have derivative `e'` and `e'` derivative `e''` on `[c, d]`, with `e''` square integrable and
`e c = e d = 0`. Then `∫ e'² ≤ ((d - c) / π)² ∫ e''²`. -/
theorem integral_sq_deriv_le_of_eq_zero {c d : ℝ} (hcd : c ≤ d) {e e' e'' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc c d, HasDerivWithinAt e (e' x) (Icc c d) x)
    (hd' : ∀ x ∈ Icc c d, HasDerivWithinAt e' (e'' x) (Icc c d) x)
    (he'' : MemLp e'' 2 (volume.restrict (Ioc c d))) (hc : e c = 0) (hd0 : e d = 0) :
    ∫ x in c..d, e' x ^ 2 ≤ ((d - c) / π) ^ 2 * ∫ x in c..d, e'' x ^ 2 := by
  rcases hcd.eq_or_lt with rfl | hcd
  · simp
  have he : ContinuousOn e (Icc c d) := fun x hx ↦ (hd x hx).continuousWithinAt
  have he' : ContinuousOn e' (Icc c d) := fun x hx ↦ (hd' x hx).continuousWithinAt
  have hdi : ∀ x ∈ Ioo c d, HasDerivAt e (e' x) x := fun x hx ↦
    (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hdi' : ∀ x ∈ Ioo c d, HasDerivAt e' (e'' x) x := fun x hx ↦
    (hd' x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  set κ := (d - c) / π
  have hκ : 0 < κ := div_pos (sub_pos.2 hcd) Real.pi_pos
  have hI'' : IntervalIntegrable e'' volume c d :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).2 (he''.integrable one_le_two)
  have hIsq'' : IntervalIntegrable (fun x ↦ e'' x ^ 2) volume c d :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).2 he''.integrable_sq
  have hIesq : IntervalIntegrable (fun x ↦ e x ^ 2) volume c d :=
    (he.pow 2).intervalIntegrable_of_Icc hcd.le
  -- Integration by parts: `∫ e'² = -∫ e'' e`.
  have hparts : ∫ x in c..d, e' x ^ 2 = -∫ x in c..d, e'' x * e x := by
    have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := e') (v := e) (u' := e'')
      (v' := e') (a := c) (b := d) (by rwa [uIcc_of_le hcd.le]) (by rwa [uIcc_of_le hcd.le])
      (by rwa [min_eq_left hcd.le, max_eq_right hcd.le])
      (by rwa [min_eq_left hcd.le, max_eq_right hcd.le]) hI''
      (he'.intervalIntegrable_of_Icc hcd.le)
    rw [hc, hd0, mul_zero, mul_zero, sub_zero, zero_sub] at h
    simpa only [sq] using h
  -- Wirtinger's inequality for `e`.
  have hW : ∫ x in c..d, e x ^ 2 ≤ κ ^ 2 * ∫ x in c..d, e' x ^ 2 :=
    integral_sq_le_of_eq_zero_of_hasDerivAt hcd.le he hdi
      (he'.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self 2) hc hd0
  -- Young's inequality `-2 κ² e'' e ≤ e² + κ⁴ e''²`, integrated.
  have hY : ∫ x in c..d, -(2 * κ ^ 2) * (e'' x * e x) ≤
      ∫ x in c..d, (e x ^ 2 + κ ^ 4 * e'' x ^ 2) := by
    refine integral_mono_on hcd.le
      ((hI''.mul_continuousOn (by rwa [uIcc_of_le hcd.le])).const_mul _)
      (hIesq.add (hIsq''.const_mul _)) fun x _ ↦ ?_
    nlinarith [sq_nonneg (e x + κ ^ 2 * e'' x)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIesq (hIsq''.const_mul _),
    intervalIntegral.integral_const_mul] at hY
  rw [hparts] at hW ⊢
  refine le_of_mul_le_mul_left ?_ (pow_pos hκ 2)
  linarith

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
  refine integral_sq_deriv_le_of_eq_zero hcd.le
    (e := fun x ↦ u x - u c - (u d - u c) / (d - c) * (x - c)) (fun x hx ↦ ?_)
    (fun x hx ↦ (hd' x hx).sub_const _) hu'' (by simp) ?_
  · simpa only [mul_one] using ((hd x hx).sub_const (u c)).fun_sub
      ((((hasDerivAt_id' x).hasDerivWithinAt).sub_const c).const_mul ((u d - u c) / (d - c)))
  · rw [div_mul_cancel₀ _ (sub_pos.2 hcd).ne', sub_self]

/-- **The constant `h / π` for piecewise linear interpolation**, for a function `u` with
derivative `u'` and second derivative `u''` on `[a, b]`, with `u''` square integrable: with
`h = (b - a) / N`, the derivative of `u - I_h u` is bounded in `L²(a, b)` by `(h / π) ‖u''‖`,
written cell by cell. -/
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
    have h := integral_sq_sub_slope_le_of_hasDerivWithinAt (uniformNode_mono hab N k.le_succ)
      (fun x hx ↦ (hd x (hIcc hx)).mono hIcc) (fun x hx ↦ (hd' x (hIcc hx)).mono hIcc)
      (hu''.mono_measure (Measure.restrict_mono
        (Ioc_subset_Ioc (le_uniformNode hab N k) (uniformNode_le hab hk')) le_rfl))
    rwa [uniformNode_succ_sub] at h
  refine (Finset.sum_le_sum hcell).trans_eq ?_
  rw [← Finset.mul_sum, sum_integral_adjacent_intervals fun k hk ↦ ?_, uniformNode_zero,
    uniformNode_self a b hN.ne']
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hu''.integrable_sq).mono_set
    (by
      rw [uIcc_of_le hab, uIcc_of_le (uniformNode_mono hab N k.le_succ)]
      exact Icc_subset_Icc (le_uniformNode hab N k) (uniformNode_le hab hk))

/-- **The constant `h / π` for piecewise linear interpolation.** For `u` of class `C²` on `[a, b]`
and the uniform partition with `h = (b - a) / N`, the derivative of `u - I_h u` satisfies
`‖(u - I_h u)'‖ ≤ (h / π) ‖u''‖` in `L²(a, b)`, written cell by cell. -/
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
    ((hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
  have h₂ : EqOn (deriv (deriv u)) (derivWithin (derivWithin u (Icc a b)) (Icc a b))
      (Ioo a b) := fun x hx ↦ by
    rw [← ((hd' x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
    exact (h₁.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq
  have h := sum_integral_sq_sub_slope_le_of_hasDerivWithinAt hab N hd hd'
    ((hU'.continuousOn_derivWithin (uniqueDiffOn_Icc hab') le_rfl
      ).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2)
  rw [integral_congr_Ioo_of_le hab (f := fun x ↦ deriv (deriv u) x ^ 2)
    (g := fun x ↦ derivWithin (derivWithin u (Icc a b)) (Icc a b) x ^ 2)
    fun x hx ↦ by simp only [h₂ hx]]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le h
  refine integral_congr_Ioo_of_le (uniformNode_mono hab N k.le_succ) fun x hx ↦ ?_
  simp only [h₁ ⟨(le_uniformNode hab N k).trans_lt hx.1,
    hx.2.trans_le (uniformNode_le hab (Finset.mem_range.1 hk))⟩]

end Interpolation

end TauCeti
