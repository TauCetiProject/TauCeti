/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Field.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Holomorphic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.OneAddOfRealMul.Basic
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion

/-!
# Stieltjes functions and series

Let `μ` be a measure on `[0, ∞)`, given as a measure on `ℝ` for which almost every point is
nonnegative. Its *Stieltjes function* and its *Stieltjes series* are

`f(z) = ∫ dμ(u) / (1 + z u)` and `∑ⱼ (-1)ʲ μⱼ zʲ`, where `μⱼ = ∫ uʲ dμ(u)`.

The function is analytic off `(-∞, 0]`. The series need not converge. For `z` off the cut and
finite moments of every order `j < N`, its section of order `N` has the explicit remainder

`f(z) = ∑_{j < N} (-z)ʲ μⱼ + (-z)ᴺ ∫ uᴺ / (1 + z u) dμ(u)`.

The kernel `1 / (1 + z u)` is that of Baker and Graves-Morris. The functions of
`TauCeti.IsStieltjesFunction` are defined on `(0, ∞)` with the kernel `1 / (w + u)`; the two are
related by `w = 1 / z`. In terms of Mathlib's `MeasureTheory.resolventTransform`, we have
`f(z) = z⁻¹ * resolventTransform μ (-z⁻¹)` for nonzero `z`
(`stieltjesFun_eq_inv_mul_resolventTransform`). Neither function is Mathlib's
`StieltjesFunction`, a right-continuous monotone function.

## Main definitions

* `MeasureTheory.Measure.stieltjesFun`: the Stieltjes function of a measure.
* `MeasureTheory.Measure.stieltjesSeries`: the Stieltjes series of a measure.

## Main results

* `MeasureTheory.Measure.analyticOnNhd_slitPlane_stieltjesFun`: the Stieltjes function of a
  measure on `[0, ∞)` is analytic off the cut.
* `MeasureTheory.Measure.stieltjesFun_eq_sum_add`: the expansion with its remainder.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., CUP, 1996, §5.1, (1.1)–(1.2),
  p. 193.
-/

public section

open Complex MeasureTheory
open scoped NNReal

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {z : ℂ}

/-- The *Stieltjes function* `z ↦ ∫ dμ(u) / (1 + z u)` of a measure `μ`, meant for measures on
`[0, ∞)`. -/
noncomputable def stieltjesFun (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ u, (1 + z * u)⁻¹ ∂μ

/-- The *Stieltjes series* `∑ⱼ (-1)ʲ μⱼ Xʲ` of a measure `μ`, where `μⱼ = ∫ uʲ dμ(u)` are the
moments of `μ`. -/
noncomputable def stieltjesSeries (μ : Measure ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun j ↦ (-1) ^ j * ∫ u, u ^ j ∂μ

/-- The defining formula of the Stieltjes function. -/
theorem stieltjesFun_def (μ : Measure ℝ) (z : ℂ) :
    stieltjesFun μ z = ∫ u, (1 + z * u)⁻¹ ∂μ := (rfl)

/-- The coefficients of the Stieltjes series. -/
@[simp]
theorem coeff_stieltjesSeries (μ : Measure ℝ) (j : ℕ) :
    PowerSeries.coeff j (stieltjesSeries μ) = (-1) ^ j * ∫ u, u ^ j ∂μ :=
  PowerSeries.coeff_mk _ _

/-- The constant coefficient of the Stieltjes series is `μ.real Set.univ`,
the total mass for a finite measure and zero otherwise. -/
@[simp]
theorem constantCoeff_stieltjesSeries (μ : Measure ℝ) :
    PowerSeries.constantCoeff (stieltjesSeries μ) = μ.real Set.univ := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The value of the Stieltjes function at `0` is `μ.real Set.univ`,
the total mass for a finite measure and zero otherwise. -/
@[simp]
theorem stieltjesFun_zero (μ : Measure ℝ) : stieltjesFun μ 0 = μ.real Set.univ := by
  simp [stieltjesFun_def]

/-! ## Analyticity and the remainder -/

/-- The Stieltjes function in terms of the resolvent transform at `-1 / z`. -/
theorem stieltjesFun_eq_inv_mul_resolventTransform (μ : Measure ℝ) (hz : z ≠ 0) :
    stieltjesFun μ z = z⁻¹ * resolventTransform μ (-z⁻¹) := by
  simp only [stieltjesFun_def, TauCeti.inv_one_add_mul_eq hz, integral_const_mul,
    resolventTransform_apply, Complex.resolvent_real_eq_inv, sub_neg_eq_add, add_comm z⁻¹]

open TauCeti

/-- For a measure on `[0, ∞)`, the Stieltjes function is analytic off `(-∞, 0]`.
If the kernel is not integrable, the integral is identically zero off the cut. -/
theorem analyticOnNhd_slitPlane_stieltjesFun (hpos : ∀ᵐ u ∂μ, 0 ≤ u) :
    AnalyticOnNhd ℂ (stieltjesFun μ) slitPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_slitPlane
  -- Transport the integral to `ℝ≥0`, where the kernel `1 / (w + x)` is known to be holomorphic.
  have hmap (w : ℂ) : ∫ x : ℝ≥0, (w + ((x : ℝ) : ℂ))⁻¹ ∂μ.map Real.toNNReal =
      ∫ u, (w + (u : ℂ))⁻¹ ∂μ :=
    integral_map_toNNReal_of_ae_nonneg hpos fun u : ℝ ↦ (w + (u : ℂ))⁻¹
  have hd := analyticOnNhd_stieltjesExtension (μ := μ.map Real.toNNReal) (a := 0) (b := 0)
    _ (inv_mem_slitPlane_iff.2 hz)
  have hz0 := slitPlane_ne_zero hz
  have hinv := (hasDerivAt_inv hz0).differentiableAt
  refine ((hinv.mul (hd.differentiableAt.comp z hinv)).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
  simp [Function.comp_def, stieltjesFun_eq_inv_mul_resolventTransform μ hw, stieltjesExtension_def,
    hmap, resolventTransform_apply, Complex.resolvent_real_eq_inv, sub_neg_eq_add, add_comm]

/-- **The Stieltjes series with its remainder.** If `μ` is a measure on `[0, ∞)` with finite moments
of the orders `j < N` and `z` is not in `(-∞, 0]`, then
`∫ dμ(u) / (1 + z u) = ∑_{j < N} (-z)ʲ μⱼ + (-z)ᴺ ∫ uᴺ / (1 + z u) dμ(u)`. -/
theorem stieltjesFun_eq_sum_add (hpos : ∀ᵐ u ∂μ, 0 ≤ u) (hz : z ∈ slitPlane) {N : ℕ}
    (hint : ∀ j < N, Integrable (fun u : ℝ ↦ u ^ j) μ) :
    stieltjesFun μ z = ∑ j ∈ Finset.range N, (-z) ^ j * ((∫ u, u ^ j ∂μ : ℝ) : ℂ) +
      (-z) ^ N * ∫ u, (u : ℂ) ^ N * (1 + z * u)⁻¹ ∂μ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [stieltjesFun_def]
  have hz0 := slitPlane_ne_zero hz
  have hne : ∀ᵐ u : ℝ ∂μ, (u : ℂ) ≠ -z⁻¹ := by
    filter_upwards [hpos] with u hu
    exact sub_ne_zero.mp (by
      rw [sub_neg_eq_add]
      exact slitPlane_ne_zero (ofReal_add_mem_slitPlane (inv_mem_slitPlane_iff.2 hz) hu))
  have hk (u : ℝ) : (1 + z * u)⁻¹ = z⁻¹ * resolvent (-z⁻¹) u := by
    rw [inv_one_add_mul_eq hz0, resolvent_real_eq_inv, sub_neg_eq_add, add_comm z⁻¹]
  have hi : Integrable (resolvent (-z⁻¹)) μ := by
    have h := integrable_mul_inv_one_add_mul hpos hz ((hint 0 hN).ofReal (𝕜 := ℂ))
    simpa [hk, hz0] using h.const_mul z
  have h := resolventTransform_add_sum_eq_of_integrable (neg_ne_zero.mpr (inv_ne_zero hz0))
    hne hi hint
  rw [inv_neg, inv_inv, ← eq_sub_iff_add_eq] at h
  rw [stieltjesFun_eq_inv_mul_resolventTransform μ hz0, h, mul_sub, Finset.mul_sum,
    sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    field_simp
  · simp_rw [hk, mul_left_comm _ z⁻¹, integral_const_mul]
    exact mul_left_comm _ _ _

end MeasureTheory.Measure
