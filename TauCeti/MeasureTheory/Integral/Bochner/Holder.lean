/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Hölder-type bounds for Bochner integrals

For `r ≥ 1`, Hölder's inequality against the constant function `1` bounds the `r`-th power of the
extended norm of a Bochner integral: `‖∫ f‖ₑ ^ r ≤ μ univ ^ (r - 1) * ∫⁻ ‖f‖ₑ ^ r`. Under a measure
of mass at most one this is Jensen's inequality `‖∫ f‖ₑ ^ r ≤ ∫⁻ ‖f‖ₑ ^ r`.

Let `w` vanish almost everywhere off a set `A` of finite measure. For exponents `r, s > 0` with
`1/r + 1/s ≤ 1`, Hölder's inequality with the three exponents `r`, `s` and
`(1 - 1/r - 1/s)⁻¹`, the last applied to the indicator of `A`, gives

`‖∫ f • w‖ ≤ ‖f‖_{Lʳ} ‖w‖_{Lˢ} μ(A) ^ (1 - 1/r - 1/s)`.

The factor `μ(A) ^ (1 - 1/r - 1/s)` is what makes the inequality useful when `A` is small. In
Stampacchia's and De Giorgi's methods, `w` is a truncation `(u - k)⁺`, `A` is the superlevel set
`{u > k}`, and the power of its measure is the source of the superlinear gain that drives the
iteration.

## Main declarations

* `TauCeti.enorm_integral_rpow_le_measure_univ_rpow_mul`: the bound on `‖∫ f‖ₑ ^ r`.
* `TauCeti.MeasureTheory.norm_integral_smul_le_eLpNorm_mul_eLpNorm_mul_measureReal_rpow`: the
  inequality for a function vanishing off a set.
* `MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero`: Cauchy–Schwarz on the support; if
  `g` vanishes almost everywhere off `S`, then `‖∫ g dμ‖² ≤ μ S · ∫_S ‖g‖² dμ`.

## References

* `MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero` is adapted from grh-lean
  (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), folder `grh`, file
  `src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean` (`New.Floors.enorm_integral_sq_le`), for
  functions with values in any real normed space, with `g` vanishing almost everywhere off `S`.
-/

public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal NNReal

namespace TauCeti

/-- **Jensen's inequality for the norm of a Bochner integral**: for `r ≥ 1`, the `r`-th power of
the extended norm of `∫ f ∂μ` is at most `μ univ ^ (r - 1) * ∫⁻ ‖f‖ₑ ^ r ∂μ`. In particular it is
at most `∫⁻ ‖f‖ₑ ^ r ∂μ` when `μ` has mass at most one. No integrability or finiteness is
assumed: a non-integrable `f`, or a codomain that is not complete, has integral `0`. -/
theorem enorm_integral_rpow_le_measure_univ_rpow_mul {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : α → E) {r : ℝ} (hr : 1 ≤ r) :
    ‖∫ x, f x ∂μ‖ₑ ^ r ≤ μ Set.univ ^ (r - 1) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ :=
  (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm f) (zero_le_one.trans hr)).trans
    (rpow_lintegral_le_measure_univ_rpow_mul hr)

namespace MeasureTheory

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedRing 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- **Hölder's inequality for a function vanishing off a set.** Let `0 < r`, `0 < s` with
`1/r + 1/s ≤ 1`, let `f ∈ Lʳ` and `w ∈ Lˢ`, and suppose that `w` vanishes almost everywhere off a
set `A` of finite measure. Then

`‖∫ f • w‖ ≤ ‖f‖_{Lʳ} ‖w‖_{Lˢ} μ(A) ^ (1 - 1/r - 1/s)`. -/
theorem norm_integral_smul_le_eLpNorm_mul_eLpNorm_mul_measureReal_rpow {f : Ω → 𝕜} {w : Ω → E}
    {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s) (hrs : (r : ℝ)⁻¹ + (s : ℝ)⁻¹ ≤ 1)
    (hf : MemLp f r μ) (hw : MemLp w s μ) {A : Set Ω} (hAfin : μ A ≠ ∞)
    (hwA : ∀ᵐ x ∂μ, x ∉ A → w x = 0) :
    ‖∫ x, f x • w x ∂μ‖ ≤
      (eLpNorm f r μ).toReal * (eLpNorm w s μ).toReal *
        μ.real A ^ (1 - (r : ℝ)⁻¹ - (s : ℝ)⁻¹) := by
  -- The exponent `p` of the product `f • w`, with `1/p = 1/r + 1/s ≤ 1`.
  set p : ℝ≥0∞ := ((r : ℝ≥0∞)⁻¹ + (s : ℝ≥0∞)⁻¹)⁻¹
  have : ENNReal.HolderTriple r s p := .of _ _
  have hp : 1 / p.toReal = (r : ℝ)⁻¹ + (s : ℝ)⁻¹ := by
    simp [p, ENNReal.toReal_add, hr.ne', hs.ne']
  have hp1 : 1 ≤ p := by
    rw [ENNReal.one_le_inv, ← ENNReal.coe_inv hr.ne', ← ENNReal.coe_inv hs.ne']
    exact_mod_cast hrs
  -- Integrate over `A`, and pass from `L¹(A)` to `Lᵖ(A)` at the cost of a power of `μ(A)`.
  have key : ‖∫ x, f x • w x ∂μ‖ₑ ≤
      eLpNorm f r μ * eLpNorm w s μ * μ A ^ (1 - (r : ℝ)⁻¹ - (s : ℝ)⁻¹) := calc
    ‖∫ x, f x • w x ∂μ‖ₑ = ‖∫ x in A, f x • w x ∂μ‖ₑ := by
      rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hwA.mono fun x hx hxA => by
        simp [hx hxA])]
    _ ≤ eLpNorm (f • w) 1 (μ.restrict A) :=
      (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm (f • w) p (μ.restrict A) * μ A ^ (1 - (r : ℝ)⁻¹ - (s : ℝ)⁻¹) := by
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp1 one_pos).trans_eq ?_
      rw [Measure.restrict_apply_univ, hp]
      norm_num [sub_sub]
    _ ≤ _ := by
      gcongr
      refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := r) (q := s)
        (zero_lt_one.trans_le hp1)).trans ?_
      gcongr <;> exact Measure.restrict_le_self
  have hfin : eLpNorm f r μ * eLpNorm w s μ * μ A ^ (1 - (r : ℝ)⁻¹ - (s : ℝ)⁻¹) ≠ ∞ := by
    have : 0 ≤ 1 - (r : ℝ)⁻¹ - (s : ℝ)⁻¹ := by linarith
    finiteness [hf.eLpNorm_ne_top, hw.eLpNorm_ne_top, hAfin]
  simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def] using
    ENNReal.toReal_mono hfin key

end MeasureTheory

end TauCeti

namespace MeasureTheory

/-- **Cauchy–Schwarz on the support.** If `g` vanishes almost everywhere off `S`, then the square
of the norm of its integral is at most `μ S` times the integral of `‖g‖²` over `S`. -/
theorem eNorm_integral_sq_le_of_ae_compl_eq_zero {Z E : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Z → E} {S : Set Z}
    (hS : ∀ᵐ x ∂μ, x ∉ S → g x = 0) :
    ‖∫ x, g x ∂μ‖ₑ ^ 2 ≤ μ S * ∫⁻ x in S, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hS]
  have h := TauCeti.enorm_integral_rpow_le_measure_univ_rpow_mul (μ := μ.restrict S) g
    (r := 2) one_le_two
  norm_num [Measure.restrict_apply_univ, ENNReal.rpow_two] at h
  exact h

end MeasureTheory
