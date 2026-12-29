/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Group.NearbyNorm
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.FDeriv
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.Topology.Order.IntermediateValue

/-!
# The one-step interpolation inequality for derivatives

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let `F` be
a real normed space. This file proves that for all exponents `1 ≤ a, b ≤ ∞` there is a constant `C`
with

`‖DU‖_q ^ 2 ≤ C ‖U‖_a ‖D²U‖_b`, `2 / q = 1 / a + 1 / b`,

for every `C²` map `U : E → F` with compact support (`TauCeti.exists_eLpNorm_fderiv_sq_le`). For
`q < ∞` the inequality along a direction `v`,

`‖∂ᵥU‖_q ^ 2 ≤ 2 ^ (2 q + 9) ‖U‖_a ‖∂ᵥ²U‖_b`,

has a constant that depends on `q` only (`ContDiff.eLpNorm_fderiv_apply_sq_le_of_one_le`). For
`a = b = q = p` with `1 ≤ p ≤ ∞` the constant `4` suffices if `‖∂ᵥ²U‖_p` is replaced by
`‖v‖ ^ 2 ‖D²U‖_p` (`ContDiff.eLpNorm_fderiv_apply_sq_le_four_mul`), and `U` only has to be in
`L^p`. Both exponents may be `1`. For `p = ∞` there is also a pointwise form, Landau's inequality
`‖DU‖ ≤ √(4 A B)` for `‖U‖ ≤ A` and `‖D²U‖ ≤ B`, on every real normed space
(`ContDiff.norm_fderiv_le_sqrt_four_mul`). The one-step inequality is the step of the
Gagliardo–Nirenberg inequality with an `L^∞` endpoint
(`TauCeti.exists_eLpNorm_iteratedFDeriv_le`).

## The argument

Fix `x`, let `m = ‖∂ᵥU(x)‖ > 0`, let `r > 0`, and let `φ(s) = U(x + s v)` on `[0, r]`. Either `φ'`
moves by `m / 2` on the interval, or it stays within `m / 2` of `φ'(0)` and `φ` moves with speed at
least `m / 2`. In the first case `m ≤ 2 ∫ ‖φ''‖`, and in the second `m ≤ 16 r⁻² ∫ ‖φ‖`. In both
cases the integral may be restricted to the parameters `s ∈ [0, r]` at which `‖φ'(s)‖` and `m`
agree up to a factor of `2`.

Take `r = κ m ^ θ` with `κ > 0` and `|θ| ≤ 1`, and multiply by `m ^ (q - 1)`. By the restriction
on `s`, every power of `m = ‖∂ᵥU(x)‖` can be replaced by the same power of `‖∂ᵥU(x + s v)‖`. The
integral over `x` is then invariant under the translation by `s v`, and integrating over `s` first
gives a factor of at most `2 κ ‖∂ᵥU‖ ^ θ`. So

`∫ ‖∂ᵥU‖ ^ q ≤ C (κ ∫ ‖∂ᵥU‖ ^ (q - 1 + θ) ‖∂ᵥ²U‖ + κ⁻¹ ∫ ‖∂ᵥU‖ ^ (q - 1 - θ) ‖U‖)`.

For `θ = 1 - q / b = q / a - 1`, Hölder's inequality bounds the two integrals by
`‖∂ᵥU‖_q ^ (q - q / b) ‖∂ᵥ²U‖_b` and `‖∂ᵥU‖_q ^ (q - q / a) ‖U‖_a`, and the infimum over `κ` is the
claim. For `a = b = ∞` the inequality follows from the additive one,
`ContDiff.eLpNorm_fderiv_apply_le`, with the optimal parameter.

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3) 13
  (1959), 115–162.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

section Line

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the derivative of `φ` on `[0, r]` stays within `‖φ' 0‖ / 2` of `φ' 0`, then `φ` moves at
speed at least `‖φ' 0‖ / 2`, so `‖φ' 0‖ r ^ 2 ≤ 16 ∫₀ʳ ‖φ‖`. -/
private theorem ofReal_norm_deriv_zero_mul_sq_le {φ : ℝ → F} (hφ : Differentiable ℝ φ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ s ∈ Icc 0 r, ‖deriv φ s - deriv φ 0‖ ≤ ‖deriv φ 0‖ / 2) :
    ENNReal.ofReal (‖deriv φ 0‖ * r ^ 2) ≤ 16 * ∫⁻ s in Icc 0 r, ‖φ s‖ₑ := by
  set m := ‖deriv φ 0‖
  have hmeas : Measurable fun s ↦ ‖φ s‖ₑ := hφ.continuous.eNorm.measurable
  -- Two points of `[0, r]` at distance `r / 2` have values at distance at least `m r / 4`.
  have hsep (s : ℝ) (hs : s ∈ Icc 0 (r / 2)) :
      ENNReal.ofReal (m * r / 4) ≤ ‖φ s‖ₑ + ‖φ (s + r / 2)‖ₑ := by
    have hmv := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le'
      (fun t _ ↦ (hφ t).hasDerivAt.hasDerivWithinAt) h (x := s) (y := s + r / 2)
      ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity)] at hmv
    have hsmul : ‖(r / 2) • deriv φ 0‖ = r / 2 * m := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri := norm_le_norm_add_norm_sub (φ (s + r / 2) - φ s) ((r / 2) • deriv φ 0)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [norm_sub_le (φ (s + r / 2)) (φ s)]
  have hshift : ∫⁻ s in Icc 0 (r / 2), ‖φ (s + r / 2)‖ₑ ≤ ∫⁻ s in Icc 0 r, ‖φ s‖ₑ := by
    rw [← (measurePreserving_add_right volume (r / 2)).setLIntegral_comp_preimage
      measurableSet_Icc hmeas]
    exact lintegral_mono_set fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hle : ENNReal.ofReal (m * r / 4) * ENNReal.ofReal (r / 2) ≤
      2 * ∫⁻ s in Icc 0 r, ‖φ s‖ₑ :=
    calc ENNReal.ofReal (m * r / 4) * ENNReal.ofReal (r / 2)
        = ∫⁻ _ in Icc 0 (r / 2), ENNReal.ofReal (m * r / 4) := by simp
      _ ≤ ∫⁻ s in Icc 0 (r / 2), (‖φ s‖ₑ + ‖φ (s + r / 2)‖ₑ) :=
          setLIntegral_mono' measurableSet_Icc hsep
      _ = (∫⁻ s in Icc 0 (r / 2), ‖φ s‖ₑ) + ∫⁻ s in Icc 0 (r / 2), ‖φ (s + r / 2)‖ₑ :=
          lintegral_add_left hmeas _
      _ ≤ (∫⁻ s in Icc 0 r, ‖φ s‖ₑ) + ∫⁻ s in Icc 0 r, ‖φ s‖ₑ :=
          add_le_add (lintegral_mono_set (Icc_subset_Icc_right (by linarith))) hshift
      _ = 2 * ∫⁻ s in Icc 0 r, ‖φ s‖ₑ := (two_mul _).symm
  calc ENNReal.ofReal (m * r ^ 2)
      = 8 * (ENNReal.ofReal (m * r / 4) * ENNReal.ofReal (r / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 8,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ 8 * (2 * ∫⁻ s in Icc 0 r, ‖φ s‖ₑ) := by gcongr
    _ = 16 * ∫⁻ s in Icc 0 r, ‖φ s‖ₑ := by rw [← mul_assoc]; norm_num

/-- The parameters in `[0, r]` at which `‖φ'‖` is within a factor `2` of `‖φ' 0‖`. -/
private def comparableSet (φ : ℝ → F) (r : ℝ) : Set ℝ :=
  Icc 0 r ∩ {s | ‖deriv φ 0‖ ≤ 2 * ‖deriv φ s‖ ∧ ‖deriv φ s‖ ≤ 2 * ‖deriv φ 0‖}

/-- A parameter at which `φ'` is within `‖φ' 0‖ / 2` of `φ' 0` lies in `comparableSet`. -/
private theorem mem_comparableSet {φ : ℝ → F} {r t : ℝ} (ht : t ∈ Icc 0 r)
    (h : ‖deriv φ t - deriv φ 0‖ ≤ ‖deriv φ 0‖ / 2) : t ∈ comparableSet φ r :=
  ⟨ht, by linarith [half_norm_le_norm_of_norm_sub_le_half h],
    norm_le_two_mul_norm_of_norm_sub_le_half h⟩

/-- If the derivative of `φ` moves by more than `‖φ' 0‖ / 2` on `[0, r]`, then it does so while
its norm is within a factor `2` of `‖φ' 0‖`, so `‖φ' 0‖ ≤ 2 ∫ ‖φ''‖` over these parameters. -/
private theorem ofReal_norm_deriv_zero_le {φ : ℝ → F} (hφ : ContDiff ℝ 2 φ) {r : ℝ}
    (h : ∃ s ∈ Icc 0 r, ‖deriv φ 0‖ / 2 < ‖deriv φ s - deriv φ 0‖) :
    ENNReal.ofReal ‖deriv φ 0‖ ≤ 2 * ∫⁻ s in comparableSet φ r, ‖deriv (deriv φ) s‖ₑ := by
  obtain ⟨s₁, hs₁, hs₁m⟩ := h
  set m := ‖deriv φ 0‖
  have hφ' : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv (n := 1)).1 hφ |>.2.2
  set k : ℝ → ℝ := fun s ↦ ‖deriv φ s - deriv φ 0‖
  have hk : Continuous k := (hφ'.continuous.sub continuous_const).norm
  have hk0 : k 0 ≤ m / 2 := by simpa [k] using div_nonneg (norm_nonneg _) zero_le_two
  -- The first parameter at which `φ'` is at distance `m / 2` from `φ' 0`.
  obtain ⟨s₀, hs₀, hs₀m, hbefore⟩ := hk.continuousOn.neg.exists_first_eq_of_le_of_le
    (c := -(m / 2)) hs₁.1 (neg_le_neg hk0) (neg_le_neg hs₁m.le)
  replace hs₀m : k s₀ = m / 2 := neg_inj.1 hs₀m
  have hsub : Icc 0 s₀ ⊆ comparableSet φ r := fun t ht ↦
    mem_comparableSet ⟨ht.1, ht.2.trans (hs₀.2.trans hs₁.2)⟩ (neg_le_neg_iff.1 (hbefore t ht))
  calc ENNReal.ofReal m = 2 * ‖deriv φ s₀ - deriv φ 0‖ₑ := by
        rw [← ofReal_norm, show ‖deriv φ s₀ - deriv φ 0‖ = m / 2 from hs₀m,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ 2 * ∫⁻ s in Icc 0 s₀, ‖deriv (deriv φ) s‖ₑ := by
        gcongr
        exact eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hφ'.contDiffOn hs₀.1
    _ ≤ 2 * ∫⁻ s in comparableSet φ r, ‖deriv (deriv φ) s‖ₑ := by
        gcongr

/-- **The one-dimensional alternative.** On an interval `[0, r]`, either `φ'` moves by
`‖φ' 0‖ / 2`, or `φ` has speed at least `‖φ' 0‖ / 2`. In both cases only the parameters at which
`‖φ'‖` is within a factor `2` of `‖φ' 0‖` are needed to bound `‖φ' 0‖`. -/
private theorem ofReal_norm_deriv_zero_le_setLIntegral {φ : ℝ → F} (hφ : ContDiff ℝ 2 φ) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal ‖deriv φ 0‖ ≤ ∫⁻ s in comparableSet φ r,
      (2 * ‖deriv (deriv φ) s‖ₑ + ENNReal.ofReal (16 / r ^ 2) * ‖φ s‖ₑ) := by
  by_cases h : ∃ s ∈ Icc 0 r, ‖deriv φ 0‖ / 2 < ‖deriv φ s - deriv φ 0‖
  · refine (ofReal_norm_deriv_zero_le hφ h).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact lintegral_mono fun s ↦ le_self_add
  push Not at h
  have hsub : Icc 0 r ⊆ comparableSet φ r := fun t ht ↦ mem_comparableSet ht (h t ht)
  calc ENNReal.ofReal ‖deriv φ 0‖
      = ENNReal.ofReal (1 / r ^ 2) * ENNReal.ofReal (‖deriv φ 0‖ * r ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal (1 / r ^ 2) * (16 * ∫⁻ s in Icc 0 r, ‖φ s‖ₑ) := by
        gcongr
        exact ofReal_norm_deriv_zero_mul_sq_le (hφ.differentiable two_ne_zero) hr.le h
    _ = ENNReal.ofReal (16 / r ^ 2) * ∫⁻ s in Icc 0 r, ‖φ s‖ₑ := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (16 / r ^ 2) * ∫⁻ s in comparableSet φ r, ‖φ s‖ₑ := by gcongr
    _ ≤ _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun s ↦ le_add_self

end Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integrand of the Tonelli argument at the point `y`, for `n = ‖∂ᵥU y‖`, with `W` and `V`
the norms of `∂ᵥ²U y` and `U y`. -/
private def stepWeight (q θ κ n : ℝ) (W V : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ q * n ^ (q - 1)) * W +
    ENNReal.ofReal (2 ^ (q + 5) * (κ ^ 2)⁻¹ * n ^ (q - 1 - 2 * θ)) * V

/-- The kernel of the Tonelli argument: `stepWeight` over the parameters `s ∈ [0, 2 κ n ^ θ]`. -/
private def stepKernel (q θ κ : ℝ) (h : E → ℝ) (W V : E → ℝ≥0∞) : E × ℝ → ℝ≥0∞ :=
  {p | h p.1 ≠ 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * κ * h p.1 ^ θ}.indicator
    fun p ↦ stepWeight q θ κ (h p.1) (W p.1) (V p.1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem measurable_stepKernel (q θ κ : ℝ) {h : E → ℝ} {W V : E → ℝ≥0∞} (hh : Measurable h)
    (hW : Measurable W) (hV : Measurable V) : Measurable (stepKernel q θ κ h W V) := by
  have hh' : Measurable fun p : E × ℝ ↦ h p.1 := hh.comp measurable_fst
  refine Measurable.indicator ?_ ?_
  · unfold stepWeight
    fun_prop
  · exact (hh' (measurableSet_singleton 0).compl).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd ((hh'.pow_const θ).const_mul _)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- Integrating the kernel in the parameter multiplies `stepWeight` by the length
`2 κ n ^ θ`. -/
private theorem lintegral_stepKernel_le {q θ κ : ℝ} (hκ : 0 < κ) {h : E → ℝ} (hh : ∀ y, 0 ≤ h y)
    (W V : E → ℝ≥0∞) (y : E) :
    ∫⁻ s, stepKernel q θ κ h W V (y, s) ≤
      ENNReal.ofReal (2 ^ (q + 1) * κ) * (ENNReal.ofReal (h y ^ (q - 1 + θ)) * W y) +
        ENNReal.ofReal (2 ^ (q + 6) * κ⁻¹) * (ENNReal.ofReal (h y ^ (q - 1 - θ)) * V y) := by
  rcases (hh y).eq_or_lt with h0 | h0
  · simp [stepKernel, ← h0]
  have hker (s : ℝ) : stepKernel q θ κ h W V (y, s) =
      (Icc 0 (2 * κ * h y ^ θ)).indicator (fun _ ↦ stepWeight q θ κ (h y) (W y) (V y)) s := by
    simp [stepKernel, indicator, h0.ne']
  -- The coefficients of `W y` and `V y`, multiplied by the length of the segment.
  have e₁ : 2 ^ q * h y ^ (q - 1) * (2 * κ * h y ^ θ) = 2 ^ (q + 1) * κ * h y ^ (q - 1 + θ) := by
    rw [Real.rpow_add h0, Real.rpow_add two_pos, Real.rpow_one]
    ring
  have e₂ : 2 ^ (q + 5) * (κ ^ 2)⁻¹ * h y ^ (q - 1 - 2 * θ) * (2 * κ * h y ^ θ) =
      2 ^ (q + 6) * κ⁻¹ * h y ^ (q - 1 - θ) := by
    rw [show q - 1 - θ = q - 1 - 2 * θ + θ by ring, Real.rpow_add h0,
      show q + 6 = q + 5 + 1 by ring, Real.rpow_add two_pos (q + 5), Real.rpow_one]
    field_simp
  simp_rw [hker]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, stepWeight, add_mul]
  refine le_of_eq (congr_arg₂ (· + ·) ?_ ?_)
  · rw [mul_right_comm _ (W y), ← ENNReal.ofReal_mul (by positivity), e₁, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
  · rw [mul_right_comm _ (V y), ← ENNReal.ofReal_mul (by positivity), e₂, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- If `m` and `n` agree up to a factor of two, then the one-dimensional bound for `m`, on a segment
of length `κ m ^ θ` and multiplied by `m ^ (q - 1)`, is at most the weight `stepWeight` at `n`. -/
private theorem ofReal_rpow_mul_le_stepWeight {q θ κ m n : ℝ} (hq : 1 ≤ q) (hθ : |θ| ≤ 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ 2 * n) (hnm : n ≤ 2 * m) (W V : ℝ≥0∞) :
    ENNReal.ofReal (m ^ (q - 1)) * (2 * W + ENNReal.ofReal (16 / (κ * m ^ θ) ^ 2) * V) ≤
      stepWeight q θ κ n W V := by
  -- Replace the powers of `m` by powers of the comparable number `n`.
  have h₁ : m ^ (q - 1) ≤ 2 ^ (q - 1) * n ^ (q - 1) := by
    simpa only [abs_of_nonneg (sub_nonneg.2 hq)] using
      Real.rpow_le_rpow_abs_mul_rpow hm hn hmn hnm (q - 1)
  have h₃ : m ^ (-(2 * θ)) ≤ 4 * n ^ (-(2 * θ)) := by
    refine (Real.rpow_le_rpow_abs_mul_rpow hm hn hmn hnm _).trans ?_
    gcongr
    calc (2 : ℝ) ^ |-(2 * θ)| ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [abs_neg, abs_mul, abs_two]; linarith)
      _ = 4 := by norm_num
  simp only [stepWeight, mul_add]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  · calc m ^ (q - 1) * 2 ≤ 2 ^ (q - 1) * n ^ (q - 1) * 2 := by gcongr
      _ = 2 ^ q * n ^ (q - 1) := by
        rw [Real.rpow_sub_one two_ne_zero]
        ring
  · have hsq : (m ^ θ) ^ 2 = (m ^ (-(2 * θ)))⁻¹ := by
      rw [Real.rpow_neg hm.le, inv_inv, mul_comm, Real.rpow_mul hm.le, Real.rpow_two]
    calc m ^ (q - 1) * (16 / (κ * m ^ θ) ^ 2)
        = 16 * (κ ^ 2)⁻¹ * (m ^ (q - 1) * m ^ (-(2 * θ))) := by
          rw [mul_pow, hsq]
          field_simp
      _ ≤ 16 * (κ ^ 2)⁻¹ * (2 ^ (q - 1) * n ^ (q - 1) * (4 * n ^ (-(2 * θ)))) := by gcongr
      _ = 2 ^ (q + 5) * (κ ^ 2)⁻¹ * n ^ (q - 1 - 2 * θ) := by
          rw [show q - 1 - 2 * θ = q - 1 + -(2 * θ) by ring, Real.rpow_add hn,
            show q + 5 = q - 1 + (6 : ℕ) by push_cast; ring, Real.rpow_add two_pos,
            Real.rpow_natCast]
          ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem deriv_comp_line {U : E → F} (hU : ContDiff ℝ 2 U) (x v : E) :
    deriv (fun s : ℝ ↦ U (x + s • v)) = fun s ↦ fderiv ℝ U (x + s • v) v :=
  funext fun _ ↦ (hU.differentiable two_ne_zero _).deriv_comp_add_smul

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem deriv_deriv_comp_line {U : E → F} (hU : ContDiff ℝ 2 U) (x v : E) :
    deriv (deriv fun s : ℝ ↦ U (x + s • v)) =
      fun s ↦ fderiv ℝ (fun z ↦ fderiv ℝ U z v) (x + s • v) v := by
  rw [deriv_comp_line hU]
  exact funext fun _ ↦
    ((hU.fderiv_apply_const one_add_one_eq_two.le v).differentiable one_ne_zero
      _).deriv_comp_add_smul

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The pointwise step.** With `h = ‖∂ᵥU‖`, the one-dimensional alternative on the segment of
length `κ h(x) ^ θ` from `x` in the direction `v` bounds `h(x) ^ q` by the integral of the kernel
along that direction. -/
private theorem ofReal_rpow_le_lintegral_stepKernel {U : E → F} (hU : ContDiff ℝ 2 U) (v : E)
    {q θ κ : ℝ} (hq : 1 ≤ q) (hθ : |θ| ≤ 1) (hκ : 0 < κ) (x : E) :
    ENNReal.ofReal (‖fderiv ℝ U x v‖ ^ q) ≤
      ∫⁻ s, stepKernel q θ κ (fun y ↦ ‖fderiv ℝ U y v‖)
        (fun y ↦ ‖fderiv ℝ (fun z ↦ fderiv ℝ U z v) y v‖ₑ) (fun y ↦ ‖U y‖ₑ) (x + s • v, s) := by
  set φ : ℝ → F := fun s ↦ U (x + s • v)
  have hφ : ContDiff ℝ 2 φ := hU.comp (by fun_prop)
  have hφ' : deriv φ = fun s ↦ fderiv ℝ U (x + s • v) v := deriv_comp_line hU x v
  have hφ'' : deriv (deriv φ) = fun s ↦ fderiv ℝ (fun z ↦ fderiv ℝ U z v) (x + s • v) v :=
    deriv_deriv_comp_line hU x v
  have hm : ‖fderiv ℝ U x v‖ = ‖deriv φ 0‖ := by simp [hφ']
  rw [hm]
  rcases (norm_nonneg (deriv φ 0)).eq_or_lt with h0 | h0
  · simp [← h0, Real.zero_rpow (by linarith : q ≠ 0)]
  set m := ‖deriv φ 0‖
  have hr : 0 < κ * m ^ θ := by positivity
  have hS : MeasurableSet (comparableSet φ (κ * m ^ θ)) := by
    have : Continuous (deriv φ) := hφ.continuous_deriv one_le_two
    exact measurableSet_Icc.inter ((isClosed_le continuous_const (this.norm.const_mul 2)).inter
      (isClosed_le this.norm continuous_const)).measurableSet
  have hle : ENNReal.ofReal (m ^ q) ≤
      ∫⁻ s, (comparableSet φ (κ * m ^ θ)).indicator (fun s ↦ ENNReal.ofReal (m ^ (q - 1)) *
        (2 * ‖deriv (deriv φ) s‖ₑ + ENNReal.ofReal (16 / (κ * m ^ θ) ^ 2) * ‖φ s‖ₑ)) s := by
    rw [lintegral_indicator hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show m ^ q = m ^ (q - 1) * m by rw [← Real.rpow_add_one h0.ne', sub_add_cancel],
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact ofReal_norm_deriv_zero_le_setLIntegral hφ hr
  refine hle.trans (lintegral_mono fun s ↦ indicator_le (g := fun s ↦ stepKernel q θ κ _ _ _
    (x + s • v, s)) (fun t ht ↦ ?_) s)
  obtain ⟨⟨ht0, htr⟩, hmn, hnm⟩ := ht
  have hn : ‖fderiv ℝ U (x + t • v) v‖ = ‖deriv φ t‖ := by rw [hφ']
  have hn0 : 0 < ‖deriv φ t‖ := by linarith
  have h₂ : m ^ θ ≤ 2 * ‖deriv φ t‖ ^ θ := by
    refine (Real.rpow_le_rpow_abs_mul_rpow h0 hn0 hmn hnm θ).trans ?_
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hθ
  rw [stepKernel, indicator_of_mem (by
    refine ⟨by simpa only [hn] using hn0.ne', ht0, htr.trans ?_⟩
    simp only [hn]
    nlinarith)]
  simp only [hn, hφ'']
  exact ofReal_rpow_mul_le_stepWeight hq hθ h0 hn0 hmn hnm _ _

/-- **The integrated step.** For every `κ > 0`, the integral of `‖∂ᵥU‖ ^ q` is at most a multiple of
`κ ∫ ‖∂ᵥU‖ ^ (q - 1 + θ) ‖∂ᵥ²U‖ + κ⁻¹ ∫ ‖∂ᵥU‖ ^ (q - 1 - θ) ‖U‖`. -/
private theorem lintegral_rpow_norm_fderiv_apply_le {U : E → F} (hU : ContDiff ℝ 2 U) (v : E)
    {q θ κ : ℝ} (hq : 1 ≤ q) (hθ : |θ| ≤ 1) (hκ : 0 < κ) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ U x v‖ ^ q) ∂μ ≤
      ENNReal.ofReal (2 ^ (q + 1) * κ) * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ U x v‖ ^ (q - 1 + θ)) *
          ‖fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v‖ₑ ∂μ +
        ENNReal.ofReal (2 ^ (q + 6) * κ⁻¹) *
          ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ U x v‖ ^ (q - 1 - θ)) * ‖U x‖ₑ ∂μ := by
  have hg : ContDiff ℝ 1 fun y ↦ fderiv ℝ U y v := hU.fderiv_apply_const one_add_one_eq_two.le v
  have hh : Measurable fun y ↦ ‖fderiv ℝ U y v‖ := hg.continuous.norm.measurable
  have hW : Measurable fun y ↦ ‖fderiv ℝ (fun z ↦ fderiv ℝ U z v) y v‖ₑ :=
    (hg.continuous_fderiv_apply_const one_ne_zero v).eNorm.measurable
  have hV : Measurable fun y ↦ ‖U y‖ₑ := hU.continuous.eNorm.measurable
  refine (lintegral_mono fun x ↦ ofReal_rpow_le_lintegral_stepKernel hU v hq hθ hκ x).trans ?_
  rw [lintegral_lintegral_add_right_eq_self (measurable_stepKernel q θ κ hh hW hV)
    (g := fun s : ℝ ↦ s • v) (by fun_prop)]
  refine (lintegral_mono fun y ↦ lintegral_stepKernel_le hκ (fun _ ↦ norm_nonneg _) _ _ y).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Optimizing the integrated step over the scale `κ`. -/
private theorem sq_le_of_forall_rpow_le {q s t : ℝ} {Y A B : ℝ≥0∞} (hY : Y ≠ ∞) (hA : A ≠ ∞)
    (hB : B ≠ ∞) (hst : s + t = 2)
    (h : ∀ κ : ℝ, 0 < κ → Y ^ q ≤ ENNReal.ofReal (2 ^ (q + 1) * κ) * (Y ^ (q - t) * B) +
      ENNReal.ofReal (2 ^ (q + 6) * κ⁻¹) * (Y ^ (q - s) * A)) :
    Y ^ 2 ≤ ENNReal.ofReal (2 ^ (2 * q + 9)) * A * B := by
  rcases eq_or_ne Y 0 with rfl | hY0
  · simp
  -- Optimize over `κ`, with the powers of two absorbed into the two coefficients.
  have hsq : (Y ^ q) ^ 2 ≤ 4 * (ENNReal.ofReal (2 ^ (q + 1)) * (Y ^ (q - t) * B)) *
      (ENNReal.ofReal (2 ^ (q + 6)) * (Y ^ (q - s) * A)) := by
    refine ENNReal.sq_le_four_mul_mul_of_forall_le (by finiteness [hY0])
      (by finiteness [hY0]) fun ε hε ↦ ?_
    refine (h ε hε).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  have e₁ : (Y ^ q) ^ 2 = Y ^ (q - s) * Y ^ (q - t) * Y ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast Y, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ hY0 hY, ← ENNReal.rpow_add _ _ hY0 hY]
    congr 1
    push_cast
    linarith
  have e₂ : ENNReal.ofReal (2 ^ (2 * q + 9)) =
      4 * ENNReal.ofReal (2 ^ (q + 1)) * ENNReal.ofReal (2 ^ (q + 6)) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity),
      show 2 * q + 9 = (2 : ℕ) + (q + 1) + (q + 6) by push_cast; ring, Real.rpow_add two_pos,
      Real.rpow_add two_pos, Real.rpow_natCast]
    norm_num
  refine (ENNReal.mul_le_mul_iff_right (a := Y ^ (q - s) * Y ^ (q - t))
    (by simp [ENNReal.rpow_eq_zero_iff, hY0, hY]) (by finiteness [hY0])).1 ?_
  rw [← e₁, e₂]
  exact hsq.trans_eq (by ring)

/-- The integrated step with Hölder's inequality applied to both integrals, for the exponents
`1 / a + 1 / b = 2 / q` and every scale `κ > 0`. -/
private theorem eLpNorm_fderiv_apply_rpow_le {U : E → F} (hU : ContDiff ℝ 2 U) (v : E) {q : ℝ}
    {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) [ENNReal.HolderTriple a b (ENNReal.ofReal (q / 2))]
    {κ : ℝ} (hκ : 0 < κ) :
    eLpNorm (fun x ↦ fderiv ℝ U x v) (ENNReal.ofReal q) μ ^ q ≤
      ENNReal.ofReal (2 ^ (q + 1) * κ) *
          (eLpNorm (fun x ↦ fderiv ℝ U x v) (ENNReal.ofReal q) μ ^ (q - q * b.toReal⁻¹) *
            eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v) b μ) +
        ENNReal.ofReal (2 ^ (q + 6) * κ⁻¹) *
          (eLpNorm (fun x ↦ fderiv ℝ U x v) (ENNReal.ofReal q) μ ^ (q - q * a.toReal⁻¹) *
            eLpNorm U a μ) := by
  have hq : 1 ≤ q := ENNReal.HolderTriple.one_le_of_ofReal_div_two ha hb
  have hq0 : 0 < q := by linarith
  have hab : q * a.toReal⁻¹ + q * b.toReal⁻¹ = 2 :=
    ENNReal.HolderTriple.mul_toReal_inv_add_mul_toReal_inv_eq_two hq0
  -- For `c = a, b`, the exponents `q / (q - q / c)` and `c` are conjugate, and `q / c ≤ q`.
  have hconj {c : ℝ≥0∞} (hc : 1 ≤ c) :
      ENNReal.HolderTriple (ENNReal.ofReal ((q - q * c.toReal⁻¹) / q))⁻¹ c 1 := by
    rw [sub_div, div_self hq0.ne', mul_div_cancel_left₀ _ hq0.ne']
    exact ENNReal.HolderConjugate.inv_ofReal_one_sub_toReal_inv hc
  have hle {c : ℝ≥0∞} (hc : 1 ≤ c) : q * c.toReal⁻¹ ≤ q :=
    mul_le_of_le_one_right hq0.le (by simpa using ENNReal.one_sub_one_div_toReal_nonneg hc)
  have := hconj ha
  have := hconj hb
  have hα := hle ha
  have hβ := hle hb
  have hα0 : 0 ≤ q * a.toReal⁻¹ := by positivity
  have hβ0 : 0 ≤ q * b.toReal⁻¹ := by positivity
  have hw : ContDiff ℝ 1 fun x ↦ fderiv ℝ U x v := hU.fderiv_apply_const one_add_one_eq_two.le v
  rw [← eLpNorm_eNorm _ hw.continuous.aestronglyMeasurable,
    ← lintegral_rpow_eq_eLpNorm_ofReal_rpow hw.continuous.eNorm.measurable.aemeasurable hq0,
    eLpNorm_eNorm _ hw.continuous.aestronglyMeasurable]
  simp_rw [← ofReal_norm (fderiv ℝ U _ v), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  refine (lintegral_rpow_norm_fderiv_apply_le hU v hq (θ := 1 - q * b.toReal⁻¹)
    (abs_le.2 ⟨by linarith, by linarith⟩) hκ).trans ?_
  rw [show q - 1 + (1 - q * b.toReal⁻¹) = q - q * b.toReal⁻¹ by ring,
    show q - 1 - (1 - q * b.toReal⁻¹) = q - q * a.toReal⁻¹ by linarith]
  gcongr
  · exact lintegral_ofReal_rpow_norm_mul_enorm_le hw.continuous.aestronglyMeasurable
      (hw.continuous_fderiv_apply_const one_ne_zero v).aestronglyMeasurable hq0 (by linarith)
  · exact lintegral_ofReal_rpow_norm_mul_enorm_le hw.continuous.aestronglyMeasurable
      hU.continuous.aestronglyMeasurable hq0 (by linarith)

/-- **The one-step interpolation inequality along a direction.** Let `1 ≤ a, b ≤ ∞` and
`1 ≤ q < ∞` with `1 / a + 1 / b = 2 / q`. For a `C²` function `U` with compact support and a
direction `v`,

`‖∂ᵥU‖_q ^ 2 ≤ 2 ^ (2 q + 9) ‖U‖_a ‖∂ᵥ²U‖_b`.

The condition `1 ≤ q` follows from the relation between the exponents. For `2 ≤ q` and values in an
inner product space, `ContDiff.eLpNorm_fderiv_apply_sq_le` has the constant `q - 1`. -/
theorem _root_.ContDiff.eLpNorm_fderiv_apply_sq_le_of_one_le {U : E → F} (hU : ContDiff ℝ 2 U)
    (hc : HasCompactSupport U) (v : E) {q : ℝ} {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [ENNReal.HolderTriple a b (ENNReal.ofReal (q / 2))] :
    eLpNorm (fun x ↦ fderiv ℝ U x v) (ENNReal.ofReal q) μ ^ 2 ≤
      ENNReal.ofReal (2 ^ (2 * q + 9)) * eLpNorm U a μ *
        eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v) b μ := by
  have hw : ContDiff ℝ 1 fun x ↦ fderiv ℝ U x v := hU.fderiv_apply_const one_add_one_eq_two.le v
  have hwc : HasCompactSupport fun x ↦ fderiv ℝ U x v := hc.fderiv_apply (𝕜 := ℝ) v
  exact sq_le_of_forall_rpow_le
    (hw.continuous.memLp_of_hasCompactSupport hwc).eLpNorm_ne_top
    (hU.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top
    ((hw.continuous_fderiv_apply_const one_ne_zero v).memLp_of_hasCompactSupport
      (hwc.fderiv_apply (𝕜 := ℝ) v)).eLpNorm_ne_top
    (ENNReal.HolderTriple.mul_toReal_inv_add_mul_toReal_inv_eq_two
      (one_pos.trans_le (ENNReal.HolderTriple.one_le_of_ofReal_div_two ha hb)))
    fun _ hκ ↦ eLpNorm_fderiv_apply_rpow_le hU v ha hb hκ

/-- **The one-step interpolation inequality along a direction with equal exponents.** For
`1 ≤ p ≤ ∞`, a `C²` function `U` with `‖U‖_p < ∞` and a direction `v`,

`‖∂ᵥU‖_p ^ 2 ≤ 4 ‖U‖_p ‖v‖ ^ 2 ‖D²U‖_p`.

`U` need not have compact support, but `‖U‖_p` has to be finite: for a nonconstant affine map and
`p = ∞` the right-hand side is `∞ * 0 = 0`. For `p = ∞` this is the case `a = b = q = ∞` that
`ContDiff.eLpNorm_fderiv_apply_sq_le_of_one_le` leaves out. It is the additive inequality
`ContDiff.eLpNorm_fderiv_apply_le` with the optimal parameter. -/
theorem _root_.ContDiff.eLpNorm_fderiv_apply_sq_le_four_mul {U : E → F} (hU : ContDiff ℝ 2 U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hA : eLpNorm U p μ ≠ ∞) (v : E) :
    eLpNorm (fun x ↦ fderiv ℝ U x v) p μ ^ 2 ≤
      4 * eLpNorm U p μ * (‖v‖ₑ ^ 2 * eLpNorm (iteratedFDeriv ℝ 2 U) p μ) := by
  have hU' : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hD : eLpNorm (fderiv ℝ (fderiv ℝ U)) p μ = eLpNorm (iteratedFDeriv ℝ 2 U) p μ :=
    eLpNorm_congr_norm_ae (hU'.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (hU.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
      (.of_forall fun x ↦ norm_fderiv_fderiv U x)
  rcases eq_or_ne (eLpNorm U p μ) 0 with hA0 | hA0
  · obtain rfl : U = 0 := (hU.continuous.ae_eq_iff_eq μ continuous_zero).1
      ((eLpNorm_eq_zero_iff (one_pos.trans_le hp).ne').1 hA0)
    simp
  rcases eq_or_ne (‖v‖ₑ ^ 2 * eLpNorm (iteratedFDeriv ℝ 2 U) p μ) ∞ with hB | hB
  · simp [hB, hA0]
  refine (ENNReal.sq_le_four_mul_mul_of_forall_le
    (A := ‖v‖ₑ ^ 2 * eLpNorm (iteratedFDeriv ℝ 2 U) p μ) hB hA
    fun ε hε ↦ ?_).trans_eq (by ring)
  simpa only [hD, mul_assoc] using hU.eLpNorm_fderiv_apply_le (mu := μ) hp v hε

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Landau's inequality.** If a `C²` map `U` between real normed spaces satisfies `‖U‖ ≤ A` and
`‖D²U‖ ≤ B` everywhere, then `‖DU‖ ≤ √(4 A B)` everywhere.

This is the pointwise form of `ContDiff.eLpNorm_fderiv_apply_sq_le_four_mul` for `p = ∞`. The
domain need not have finite dimension. -/
theorem _root_.ContDiff.norm_fderiv_le_sqrt_four_mul {U : E → F} (hU : ContDiff ℝ 2 U) {A B : ℝ}
    (hA : ∀ x, ‖U x‖ ≤ A) (hB : ∀ x, ‖iteratedFDeriv ℝ 2 U x‖ ≤ B) (x : E) :
    ‖fderiv ℝ U x‖ ≤ √(4 * A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hU' : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right one_add_one_eq_two.le
  have hlip (y : E) : ‖fderiv ℝ U y - fderiv ℝ U x‖ ≤ B * ‖y - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hU'.differentiable one_ne_zero z)
      (fun z _ ↦ (norm_fderiv_fderiv U z).trans_le (hB z)) (mem_univ x) (mem_univ y)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  -- Taylor's formula from `x` to `x + r v` gives a quadratic in `r` which is never negative.
  have h (r : ℝ) :
      0 ≤ B / 2 * ‖v‖ ^ 2 * (r * r) + -‖fderiv ℝ U x v‖ * r + 2 * A := by
    have hT := convex_univ.norm_image_sub_sub_le_of_norm_fderiv_sub_le
      (fun y _ ↦ hU.differentiable two_ne_zero y) (fun y _ ↦ hlip y)
      (mem_univ x) (mem_univ (x + r • v))
    simp only [sub_self, norm_zero, zero_add, add_sub_cancel_left, map_smul] at hT
    have hr : r * ‖fderiv ℝ U x v‖ ≤ ‖r • fderiv ℝ U x v‖ := by
      rw [norm_smul]
      gcongr
      exact Real.le_norm_self r
    have hsq : ‖r • v‖ * ‖r • v‖ = ‖v‖ ^ 2 * (r * r) := by
      rw [norm_smul, mul_mul_mul_comm, Real.norm_eq_abs, abs_mul_abs_self]
      ring
    rw [mul_assoc, hsq] at hT
    have htri := norm_le_norm_add_norm_sub (U (x + r • v) - U x) (r • fderiv ℝ U x v)
    linarith [norm_sub_le (U (x + r • v)) (U x), hA x, hA (x + r • v)]
  have hdisc := discrim_le_zero h
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [discrim] at hdisc
  linarith

/-- The one-step inequality along a direction, for all exponents `1 ≤ a, b ≤ ∞`, with a constant
that depends only on the exponent `s`. -/
private theorem exists_eLpNorm_fderiv_apply_sq_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {a b s : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) [ENNReal.HolderTriple a b s] :
    ∃ C : ℝ≥0, ∀ U : E → F, ContDiff ℝ 2 U → HasCompactSupport U → ∀ v : E,
      eLpNorm (fun x ↦ fderiv ℝ U x v) (s * 2) μ ^ 2 ≤ C * eLpNorm U a μ *
        (‖v‖ₑ ^ 2 * eLpNorm (iteratedFDeriv ℝ 2 U) b μ) := by
  rcases eq_or_ne s ∞ with rfl | hs
  · have hab : a⁻¹ + b⁻¹ = 0 := by simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv a b ∞
    obtain ⟨rfl, rfl⟩ : a = ∞ ∧ b = ∞ := by simpa using hab
    refine ⟨4, fun U hU hc v ↦ ?_⟩
    simpa using hU.eLpNorm_fderiv_apply_sq_le_four_mul le_top
      (hU.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top v
  · obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ s = ENNReal.ofReal (q / 2) :=
      ⟨s.toReal * 2, by positivity, by simp [ENNReal.ofReal_toReal hs]⟩
    refine ⟨(2 ^ (2 * q + 9) : ℝ).toNNReal, fun U hU hc v ↦ ?_⟩
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ two_ne_zero]
    refine (hU.eLpNorm_fderiv_apply_sq_le_of_one_le hc v ha hb).trans ?_
    rw [ENNReal.ofNNReal_toNNReal, sq ‖v‖ₑ]
    have hU' : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
    gcongr
    exact eLpNorm_fderiv_fderiv_apply_le (.of_forall (hU'.differentiable one_ne_zero))
      (hU'.continuous_fderiv one_ne_zero).aestronglyMeasurable v v b

/-- **The one-step interpolation inequality.** Let `1 ≤ a, b ≤ ∞` and `1 / s = 1 / a + 1 / b`.
There is a constant `C`, depending only on `μ`, `a`, `b` and the target space `F`, such that every
compactly supported `C²` map `U` from `E` to `F` satisfies

`‖DU‖_{2 s} ^ 2 ≤ C ‖U‖_a ‖D²U‖_b`.

The exponent `2 s` is at least `1`, and it may be smaller than `2`. -/
theorem exists_eLpNorm_fderiv_sq_le (μ : Measure E) [μ.IsAddHaarMeasure] {a b s : ℝ≥0∞}
    (ha : 1 ≤ a) (hb : 1 ≤ b) [ENNReal.HolderTriple a b s] :
    ∃ C : ℝ≥0, ∀ U : E → F, ContDiff ℝ 2 U → HasCompactSupport U →
      eLpNorm (fderiv ℝ U) (s * 2) μ ^ 2 ≤
        C * eLpNorm U a μ * eLpNorm (iteratedFDeriv ℝ 2 U) b μ := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_fderiv_apply_sq_le (F := F) (s := s) μ ha hb
  -- The operator norm is controlled by the values on a basis `e`.
  set e := Module.finBasis ℝ E
  obtain ⟨K, -, hK⟩ := e.exists_opNorm_le (F := F)
  set M : ℝ≥0 := C₀ * ∑ i, ‖e i‖₊ ^ 2 with hM
  refine ⟨(K.toNNReal * Module.finrank ℝ E) ^ 2 * M, fun U hU hc ↦ ?_⟩
  set Z := M * eLpNorm U a μ * eLpNorm (iteratedFDeriv ℝ 2 U) b μ with hZ
  have hD (i : Fin (Module.finrank ℝ E)) : Continuous fun x ↦ fderiv ℝ U x (e i) :=
    (hU.fderiv_apply_const one_add_one_eq_two.le _).continuous
  have hdir (i : Fin (Module.finrank ℝ E)) :
      eLpNorm (fun x ↦ fderiv ℝ U x (e i)) (s * 2) μ ≤ Z ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
    refine (hC₀ U hU hc (e i)).trans ?_
    calc C₀ * eLpNorm U a μ * (‖e i‖ₑ ^ 2 * eLpNorm (iteratedFDeriv ℝ 2 U) b μ)
        = (C₀ * ‖e i‖₊ ^ 2 : ℝ≥0) * eLpNorm U a μ * eLpNorm (iteratedFDeriv ℝ 2 U) b μ := by
          rw [eNorm_eq_nnNorm]
          push_cast
          ring
      _ ≤ Z := by
          rw [hZ, hM]
          gcongr
          exact Finset.single_le_sum (f := fun i ↦ ‖e i‖₊ ^ 2) (fun _ _ ↦ zero_le)
            (Finset.mem_univ i)
  calc eLpNorm (fderiv ℝ U) (s * 2) μ ^ 2
      ≤ (ENNReal.ofReal K * eLpNorm (∑ i, fun x ↦ ‖fderiv ℝ U x (e i)‖) (s * 2) μ) ^ 2 := by
        gcongr
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (hU.continuous_fderiv two_ne_zero).aestronglyMeasurable (.of_forall fun x ↦ ?_) _
        rw [Finset.sum_apply, Real.norm_of_nonneg (by positivity)]
        exact hK (by positivity) fun i ↦ Finset.single_le_sum
          (f := fun i ↦ ‖fderiv ℝ U x (e i)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    _ ≤ (ENNReal.ofReal K * ∑ _i : Fin (Module.finrank ℝ E), Z ^ (2⁻¹ : ℝ)) ^ 2 := by
        gcongr
        refine (eLpNorm_sum_le (ENNReal.HolderTriple.one_le_mul_two ha hb)).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)
        exact (eLpNorm_norm _ (hD i).aestronglyMeasurable).trans_le (hdir i)
    _ = ((K.toNNReal * Module.finrank ℝ E) ^ 2 * M : ℝ≥0) * eLpNorm U a μ *
          eLpNorm (iteratedFDeriv ℝ 2 U) b μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_pow, ← ENNReal.rpow_natCast (Z ^ (2⁻¹ : ℝ)) 2, ← ENNReal.rpow_mul]
        simp [hZ, ← ENNReal.ofNNReal_toNNReal, mul_assoc]

end TauCeti
