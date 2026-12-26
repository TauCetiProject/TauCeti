/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Data.ENNReal.Inv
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
* `TauCeti.eNorm_setIntegral_le_rpow_mul_eLpNorm`: Hölder's inequality on a set `s`,
  `‖∫_s g‖ ≤ μ(s) ^ (1 - 1 / p) ‖g‖_{Lᵖ(s)}` for `1 ≤ p`.
* `TauCeti.eNorm_smul_setIntegral_le`: its rescaled form `‖c ∫_s g‖ ≤ ‖g‖_{Lᵖ(s)}` when
  `μ(s) ^ (1 - 1 / p) ‖c‖ ≤ 1`.
* `TauCeti.MeasureTheory.norm_integral_smul_le_eLpNorm_mul_eLpNorm_mul_measureReal_rpow`: the
  inequality for a function vanishing off a set.
* `TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero`: Cauchy–Schwarz on the
  support; if `g` vanishes almost everywhere off `S`, then `‖∫ g dμ‖² ≤ μ S · ∫_S ‖g‖² dμ`.

## References

* `TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero` is adapted from grh-lean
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

section SetIntegral

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {μ : Measure α} {p : ℝ≥0∞}

/-- Hölder's inequality on a set `s` against the integral: for `1 ≤ p`,
`‖∫_s g‖ ≤ μ(s) ^ (1 - 1 / p) ‖g‖_{Lᵖ(s)}`, with the `Lᵖ` norm taken on `s`. If `g` is not almost
everywhere strongly measurable on `s`, the integral is `0`. -/
theorem eNorm_setIntegral_le_rpow_mul_eLpNorm [NormedSpace ℝ F] (hp : 1 ≤ p) (s : Set α)
    (g : α → F) :
    ‖∫ x in s, g x ∂μ‖ₑ ≤ μ s ^ (1 - 1 / p.toReal) * eLpNorm g p (μ.restrict s) := by
  calc ‖∫ x in s, g x ∂μ‖ₑ ≤ eLpNorm g 1 (μ.restrict s) :=
        (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm g p (μ.restrict s) * μ.restrict s univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp one_pos
    _ = _ := by
        rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, mul_comm]

/-- **Hölder's inequality on one cell, rescaled.** If `μ(s) ^ (1 - 1 / p) ‖c‖ ≤ 1` for a set `s`
of finite measure and `1 ≤ p`, then `‖c ∫_s g‖ ≤ ‖g‖_{Lᵖ(s)}`. -/
theorem eNorm_smul_setIntegral_le [NormedSpace ℝ F] {𝕜 : Type*} [SeminormedRing 𝕜]
    [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (hp : 1 ≤ p) {s : Set α} (hμs : μ s ≠ ∞) {c : 𝕜}
    (hc : μ.real s ^ (1 - p.toReal⁻¹) * ‖c‖ ≤ 1) (g : α → F) :
    ‖c • ∫ x in s, g x ∂μ‖ₑ ≤ eLpNorm g p (μ.restrict s) := by
  have hexp : 0 ≤ 1 - p.toReal⁻¹ := by
    simpa [one_div] using ENNReal.one_div_toReal_sub_one_div_toReal_nonneg one_ne_zero hp
  have hc' : μ s ^ (1 - 1 / p.toReal) * ‖c‖ₑ ≤ 1 := by
    rw [← ofReal_measureReal hμs, ← ofReal_norm, one_div,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hexp,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_one.2 hc
  refine eNorm_smul_le.trans ?_
  calc ‖c‖ₑ * ‖∫ x in s, g x ∂μ‖ₑ
      ≤ ‖c‖ₑ * (μ s ^ (1 - 1 / p.toReal) * eLpNorm g p (μ.restrict s)) :=
        mul_le_mul_right (eNorm_setIntegral_le_rpow_mul_eLpNorm hp s g) _
    _ = μ s ^ (1 - 1 / p.toReal) * ‖c‖ₑ * eLpNorm g p (μ.restrict s) := by ring
    _ ≤ eLpNorm g p (μ.restrict s) := mul_le_of_le_one_left' hc'

end SetIntegral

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
  -- Integrate over `A`, and bound by the `Lᵖ(A)` norm at the cost of a power of `μ(A)`.
  have key : ‖∫ x, f x • w x ∂μ‖ₑ ≤
      eLpNorm f r μ * eLpNorm w s μ * μ A ^ (1 - (r : ℝ)⁻¹ - (s : ℝ)⁻¹) := calc
    ‖∫ x, f x • w x ∂μ‖ₑ = ‖∫ x in A, f x • w x ∂μ‖ₑ := by
      rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hwA.mono fun x hx hxA => by
        simp [hx hxA])]
    _ ≤ μ A ^ (1 - 1 / p.toReal) * eLpNorm (f • w) p (μ.restrict A) :=
      eNorm_setIntegral_le_rpow_mul_eLpNorm hp1 A (f • w)
    _ = eLpNorm (f • w) p (μ.restrict A) * μ A ^ (1 - (r : ℝ)⁻¹ - (s : ℝ)⁻¹) := by
      rw [hp, mul_comm, sub_sub]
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

/-- **Cauchy–Schwarz on the support.** If `g` vanishes almost everywhere off `S`, then the square
of the norm of its integral is at most `μ S` times the integral of `‖g‖²` over `S`. -/
theorem eNorm_integral_sq_le_of_ae_compl_eq_zero {g : Ω → E} {S : Set Ω}
    (hS : ∀ᵐ x ∂μ, x ∉ S → g x = 0) :
    ‖∫ x, g x ∂μ‖ₑ ^ 2 ≤ μ S * ∫⁻ x in S, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hS]
  have h := enorm_integral_rpow_le_measure_univ_rpow_mul (μ := μ.restrict S) g
    (r := 2) one_le_two
  norm_num [Measure.restrict_apply_univ, ENNReal.rpow_two] at h
  exact h

end MeasureTheory

end TauCeti
