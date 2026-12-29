/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.CauchyKernel
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Calderón's commutators and the Cauchy kernels of the curves `s ↦ s + lam * h s`

The kernels of Calderón's commutators are `((h x - h y) / (x - y)) ^ k * (x - y)⁻¹`. They are the
coefficients of the power series in `-lam` of the Cauchy kernel of the curve `s ↦ s + lam * h s`.

## Main results

* `TauCeti.hasSum_cauchyCurveKernel_ofReal_add_mul`: the series of kernels at `(x, y)`, for
  `h : ℝ → ℂ` with `‖lam * ((h x - h y) / (x - y))‖ < 1`.
* `LipschitzWith.hasSum_integral_cauchyCurveKernel_ofReal_add_mul`: the series of the integrals
  against `f y ∂μ`, for an `L`-Lipschitz `h : ℝ → ℂ` with `‖lam‖ * L < 1` and `f` with values in a
  complex normed space such that `(x - y)⁻¹ • f y` is `μ`-integrable in `y`.

## References

* A. P. Calderón, *Cauchy integrals on Lipschitz curves and related operators*, Proc. Nat. Acad.
  Sci. U.S.A. **74** (1977), 1324–1327.
-/

public section

open Complex MeasureTheory
open scoped NNReal

namespace TauCeti

/-- The Cauchy kernel of `s ↦ s + lam * h s` is `(1 - q)⁻¹ * (x - y)⁻¹` with
`q = -(lam * ((h x - h y) / (x - y)))`, the closed form of a geometric series. -/
private theorem cauchyCurveKernel_ofReal_add_mul (lam : ℂ) (h : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun s ↦ s + lam * h s) x y =
      (1 - -(lam * ((h x - h y) / (x - y))))⁻¹ * ((x : ℂ) - y)⁻¹ := by
  have hq : (-(lam * h x) - -(lam * h y)) / ((x : ℂ) - y) =
      -(lam * ((h x - h y) / (x - y))) := by ring
  have hker := cauchyCurveKernel_mul_sub 1 (fun s ↦ -(lam * h s)) x y
  simp only [one_mul, hq] at hker
  rw [mul_comm]
  simpa only [sub_neg_eq_add] using hker

/-- **The Cauchy kernel of `s ↦ s + lam * h s` as a series of commutator kernels.** Let
`h : ℝ → ℂ`, `lam : ℂ` and real `x`, `y` satisfy `‖lam * ((h x - h y) / (x - y))‖ < 1`. The Cauchy
kernel `((x + lam * h x) - (y + lam * h y))⁻¹` is the sum over `k` of `(-lam) ^ k` times the kernel
`((h x - h y) / (x - y)) ^ k * (x - y)⁻¹` of Calderón's `k`-th commutator. For `x = y` all kernels
are `0`. -/
theorem hasSum_cauchyCurveKernel_ofReal_add_mul {h : ℝ → ℂ} {lam : ℂ} {x y : ℝ}
    (hlam : ‖lam * ((h x - h y) / (x - y))‖ < 1) :
    HasSum (fun k : ℕ ↦ (-lam) ^ k * (((h x - h y) / (x - y)) ^ k * ((x : ℂ) - y)⁻¹))
      (cauchyCurveKernel (fun s ↦ s + lam * h s) x y) := by
  rw [← norm_neg] at hlam
  rw [cauchyCurveKernel_ofReal_add_mul]
  simpa only [← neg_mul, mul_pow, mul_assoc] using
    (hasSum_geometric_of_norm_lt_one hlam).mul_right ((x : ℂ) - y)⁻¹

/-- **The Cauchy integral along `s ↦ s + lam * h s` as a series of Calderón's commutators.** Let
`h : ℝ → ℂ` be `L`-Lipschitz, `‖lam‖ * L < 1`, let `μ` be a measure on `ℝ` and let `f` have values
in a complex normed space. If `(x - y)⁻¹ • f y` is `μ`-integrable in `y`, then the integral of `f`
against the Cauchy kernel `((x + lam * h x) - (y + lam * h y))⁻¹` is the sum over `k` of
`(-lam) ^ k` times its integral against `((h x - h y) / (x - y)) ^ k * (x - y)⁻¹`. For the
restriction `μ` of Lebesgue measure to `{y | η < |x - y|}`, these are the truncated operators. -/
theorem _root_.LipschitzWith.hasSum_integral_cauchyCurveKernel_ofReal_add_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {h : ℝ → ℂ} {L : ℝ≥0} (hh : LipschitzWith L h)
    {lam : ℂ} (hlam : ‖lam‖ * L < 1) {μ : Measure ℝ} {f : ℝ → E} {x : ℝ}
    (hf : Integrable (fun y : ℝ ↦ ((x : ℂ) - y)⁻¹ • f y) μ) :
    HasSum
      (fun k : ℕ ↦ (-lam) ^ k • ∫ y : ℝ, (((h x - h y) / (x - y)) ^ k * ((x : ℂ) - y)⁻¹) • f y ∂μ)
      (∫ y : ℝ, cauchyCurveKernel (fun s ↦ s + lam * h s) x y • f y ∂μ) := by
  have hle (y : ℝ) : ‖lam * ((h x - h y) / (x - y))‖ ≤ ‖lam‖ * L := by
    rw [norm_mul, norm_div, ← ofReal_sub, norm_real, ← dist_eq_norm, ← dist_eq_norm]
    gcongr
    exact div_le_of_le_mul₀ dist_nonneg L.coe_nonneg (hh.dist_le_mul x y)
  have hterm (k : ℕ) (y : ℝ) :
      (-lam) ^ k • (((h x - h y) / (x - y)) ^ k * ((x : ℂ) - y)⁻¹) • f y =
        (-(lam * ((h x - h y) / (x - y)))) ^ k • ((x : ℂ) - y)⁻¹ • f y := by
    simp only [← neg_mul, mul_pow, smul_smul, mul_assoc]
  have hmeas : Measurable fun y : ℝ ↦ -(lam * ((h x - h y) / (x - y))) := by
    have := hh.continuous.measurable
    fun_prop
  have hker (y : ℝ) : cauchyCurveKernel (fun s ↦ s + lam * h s) x y • f y =
      (1 - -(lam * ((h x - h y) / (x - y))))⁻¹ • ((x : ℂ) - y)⁻¹ • f y := by
    rw [cauchyCurveKernel_ofReal_add_mul, mul_smul]
  simpa only [← integral_smul, hterm, hker] using
    hf.hasSum_integral_pow_smul hmeas.aestronglyMeasurable hlam
      (.of_forall fun y ↦ (norm_neg _).trans_le (hle y))

end TauCeti
