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
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# The one-step interpolation inequality for derivatives

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let `F` be
a real normed space. This file proves that for all exponents `1 ≤ a, b ≤ ∞` there is a constant `C`
with

`‖DU‖_q ^ 2 ≤ C ‖U‖_a ‖D²U‖_b`, `2 / q = 1 / a + 1 / b`,

for every `C²` map `U : E → F` with compact support (`TauCeti.exists_eLpNorm_fderiv_sq_le`). For
`q < ∞` the inequality along a direction `v`,

`‖∂ᵥU‖_q ^ 2 ≤ 2 ^ (2 q + 9) ‖U‖_a ‖∂ᵥ²U‖_b`,

has a constant that depends on `q` only (`ContDiff.eLpNorm_fderiv_apply_sq_le_of_one_le`). Both
exponents may be `1`. This is the step of the Gagliardo–Nirenberg inequality with an `L^∞` endpoint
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
    have hderiv (t : ℝ) : HasDerivAt (fun t ↦ φ t - t • deriv φ 0) (deriv φ t - deriv φ 0) t := by
      simpa using (hφ t).hasDerivAt.fun_sub ((hasDerivAt_id' t).smul_const (deriv φ 0))
    have hmv := (convex_Icc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) h (x := s) (y := s + r / 2)
      ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity)] at hmv
    have hsmul : ‖(r / 2) • deriv φ 0‖ = r / 2 * m := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : ‖(r / 2) • deriv φ 0‖ ≤ ‖φ (s + r / 2) - φ s‖ + m / 2 * (r / 2) :=
      calc ‖(r / 2) • deriv φ 0‖ = ‖(φ (s + r / 2) - φ s) - (φ (s + r / 2) -
            (s + r / 2) • deriv φ 0 - (φ s - s • deriv φ 0))‖ := by
            congr 1
            module
        _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [norm_sub_le (φ (s + r / 2)) (φ s)]
  have hshift : ∫⁻ s in Icc 0 (r / 2), ‖φ (s + r / 2)‖ₑ ≤ ∫⁻ s in Icc 0 r, ‖φ s‖ₑ := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_add_right_eq_self ((Icc 0 r).indicator fun s ↦ ‖φ s‖ₑ) (r / 2)]
    refine lintegral_mono fun s ↦ indicator_le (g := fun s ↦ (Icc 0 r).indicator
      (fun s ↦ ‖φ s‖ₑ) (s + r / 2)) (fun t ht ↦ ?_) s
    rw [indicator_of_mem (show t + r / 2 ∈ Icc 0 r from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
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
  have hivt (t : ℝ) (ht : 0 ≤ t) (hkt : m / 2 ≤ k t) : ∃ s ∈ Icc 0 t, k s = m / 2 :=
    intermediate_value_Icc ht hk.continuousOn ⟨hk0, hkt⟩
  obtain ⟨s₀, ⟨hs₀, hs₀m⟩, hleast⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hk continuous_const)).exists_isLeast
      (show (Icc 0 r ∩ {s | k s = m / 2}).Nonempty by
        obtain ⟨s, hs, hsm⟩ := hivt s₁ hs₁.1 hs₁m.le
        exact ⟨s, Icc_subset_Icc_right hs₁.2 hs, hsm⟩)
  have hbefore (t : ℝ) (ht : t ∈ Icc 0 s₀) : k t ≤ m / 2 := by
    by_contra! hkt
    obtain ⟨s, hs, hsm⟩ := hivt t ht.1 hkt.le
    have hs₀s : s₀ ≤ s := hleast ⟨⟨hs.1, hs.2.trans (ht.2.trans hs₀.2)⟩, hsm⟩
    obtain rfl : t = s := le_antisymm (ht.2.trans hs₀s) hs.2
    exact hkt.ne' hsm
  have hsub : Icc 0 s₀ ⊆ comparableSet φ r := fun t ht ↦ by
    have h₁ : m ≤ ‖deriv φ t‖ + k t := by
      simpa [k, norm_sub_rev, add_comm] using norm_le_norm_add_norm_sub' (deriv φ 0) (deriv φ t)
    have h₂ : ‖deriv φ t‖ ≤ m + k t := norm_le_norm_add_norm_sub' (deriv φ t) (deriv φ 0)
    have h₃ := hbefore t ht
    exact ⟨⟨ht.1, ht.2.trans hs₀.2⟩, by linarith, by linarith [norm_nonneg (deriv φ 0)]⟩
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
  have hsub : Icc 0 r ⊆ comparableSet φ r := fun t ht ↦ by
    have h₁ : ‖deriv φ 0‖ ≤ ‖deriv φ t‖ + ‖deriv φ t - deriv φ 0‖ := by
      simpa [norm_sub_rev, add_comm] using norm_le_norm_add_norm_sub' (deriv φ 0) (deriv φ t)
    have h₂ := norm_le_norm_add_norm_sub' (deriv φ t) (deriv φ 0)
    have h₃ := h t ht
    exact ⟨ht, by linarith, by linarith [norm_nonneg (deriv φ 0)]⟩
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

/-- If two positive numbers are within a factor `2` of each other, their `t`-th powers are within
a factor `2 ^ T` for `|t| ≤ T`. -/
private theorem rpow_le_two_rpow_mul_rpow {m n t T : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m ≤ 2 * n) (hnm : n ≤ 2 * m) (ht : |t| ≤ T) : m ^ t ≤ 2 ^ T * n ^ t := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
  rcases le_total 0 t with h0 | h0
  · calc m ^ t ≤ (2 * n) ^ t := Real.rpow_le_rpow hm.le hmn h0
      _ = 2 ^ t * n ^ t := Real.mul_rpow zero_le_two hn.le
      _ ≤ 2 ^ T * n ^ t := by gcongr; exact one_le_two
  · calc m ^ t ≤ (n / 2) ^ t :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) h0
      _ = 2 ^ (-t) * n ^ t := by
          rw [Real.div_rpow hn.le zero_le_two, Real.rpow_neg zero_le_two, div_eq_inv_mul]
      _ ≤ 2 ^ T * n ^ t := by gcongr; exacts [one_le_two, by linarith]

/-- Integrating a function of `x + s v` and `s` over `x` and `s` does not see the shift. -/
private theorem lintegral_lintegral_add_smul {K : E × ℝ → ℝ≥0∞} (hK : Measurable K) (v : E) :
    ∫⁻ x, (∫⁻ s : ℝ, K (x + s • v, s)) ∂μ = ∫⁻ y, (∫⁻ s : ℝ, K (y, s)) ∂μ := by
  have hK' : Measurable fun p : E × ℝ ↦ K (p.1 + p.2 • v, p.2) :=
    hK.comp (by fun_prop : Continuous fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2)).measurable
  rw [lintegral_lintegral_swap (f := fun x s ↦ K (x + s • v, s)) hK'.aemeasurable,
    lintegral_lintegral_swap (f := fun y s ↦ K (y, s)) hK.aemeasurable]
  exact lintegral_congr fun s ↦ lintegral_add_right_eq_self (fun y ↦ K (y, s)) (s • v)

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
  simp_rw [hker]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, stepWeight, add_mul,
    mul_right_comm, mul_right_comm _ (V y), ← mul_assoc (ENNReal.ofReal (2 ^ (q + 1) * κ)),
    ← mul_assoc (ENNReal.ofReal (2 ^ (q + 6) * κ⁻¹))]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 3
  · rw [Real.rpow_add h0, Real.rpow_add two_pos, Real.rpow_one]
    ring
  · rw [show q - 1 - θ = q - 1 - 2 * θ + θ by ring, Real.rpow_add h0,
      show q + 6 = q + 5 + 1 by ring, Real.rpow_add two_pos (q + 5), Real.rpow_one]
    field_simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- If `m` and `n` agree up to a factor of two, then the one-dimensional bound for `m`, on a segment
of length `κ m ^ θ` and multiplied by `m ^ (q - 1)`, is at most the weight `stepWeight` at `n`. -/
private theorem ofReal_rpow_mul_le_stepWeight {q θ κ m n : ℝ} (hq : 1 ≤ q) (hθ : |θ| ≤ 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ 2 * n) (hnm : n ≤ 2 * m) (W V : ℝ≥0∞) :
    ENNReal.ofReal (m ^ (q - 1)) * (2 * W + ENNReal.ofReal (16 / (κ * m ^ θ) ^ 2) * V) ≤
      stepWeight q θ κ n W V := by
  -- Replace the powers of `m` by powers of the comparable number `n`.
  have h₁ : m ^ (q - 1) ≤ 2 ^ (q - 1) * n ^ (q - 1) :=
    rpow_le_two_rpow_mul_rpow hm hn hmn hnm (abs_of_nonneg (by linarith)).le
  have h₃ : m ^ (-(2 * θ)) ≤ 4 * n ^ (-(2 * θ)) := by
    have := rpow_le_two_rpow_mul_rpow (T := 2) hm hn hmn hnm (t := -(2 * θ))
      (by rw [abs_neg, abs_mul, abs_two]; linarith)
    norm_num at this
    exact this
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
    simpa using rpow_le_two_rpow_mul_rpow h0 hn0 hmn hnm hθ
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
  rw [lintegral_lintegral_add_smul (measurable_stepKernel q θ κ hh hW hV) v]
  refine (lintegral_mono fun y ↦ lintegral_stepKernel_le hκ (fun _ ↦ norm_nonneg _) _ _ y).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] [NormedSpace ℝ F] in
/-- Hölder's inequality for `‖g‖ ^ t ‖W‖`, where `t / q + 1 / b = 1`. For `t = 0` the first factor
is the constant `1` in `L^∞`. -/
private theorem lintegral_ofReal_rpow_norm_mul_enorm_le {g W : E → F}
    (hg : AEStronglyMeasurable g μ) (hW : AEStronglyMeasurable W μ) {q t : ℝ} (hq : 0 < q)
    (ht : 0 ≤ t) {b : ℝ≥0∞} [ENNReal.HolderTriple (ENNReal.ofReal (t / q))⁻¹ b 1] :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ t) * ‖W x‖ₑ ∂μ ≤
      eLpNorm g (ENNReal.ofReal q) μ ^ t * eLpNorm W b μ := by
  calc ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ t) * ‖W x‖ₑ ∂μ
      = eLpNorm (fun x ↦ ‖g x‖ ^ t * ‖W x‖) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ ‖g x‖ ^ t * ‖W x‖)
          ((hg.norm.aemeasurable.pow_const t).aestronglyMeasurable.mul hW.norm)]
        refine lintegral_congr fun x ↦ ?_
        rw [eNorm_mul, eNorm_norm, Real.eNorm_of_nonneg (by positivity)]
    _ ≤ eLpNorm (fun x ↦ ‖g x‖ ^ t) (ENNReal.ofReal (t / q))⁻¹ μ * eLpNorm (fun x ↦ ‖W x‖) b μ :=
        eLpNorm_smul_le_mul_eLpNorm (hg.norm.aemeasurable.pow_const t).aestronglyMeasurable hW.norm
    _ ≤ eLpNorm g (ENNReal.ofReal q) μ ^ t * eLpNorm W b μ := by
        rw [eLpNorm_norm W hW]
        gcongr
        exact eLpNorm_norm_rpow_le hg hq ht

/-- Optimizing the integrated step over the scale `κ`. -/
private theorem sq_le_of_forall_rpow_le {q s t : ℝ} {Y A B : ℝ≥0∞} (hY : Y ≠ ∞) (hA : A ≠ ∞)
    (hB : B ≠ ∞) (hst : s + t = 2)
    (h : ∀ κ : ℝ, 0 < κ → Y ^ q ≤ ENNReal.ofReal (2 ^ (q + 1) * κ) * (Y ^ (q - t) * B) +
      ENNReal.ofReal (2 ^ (q + 6) * κ⁻¹) * (Y ^ (q - s) * A)) :
    Y ^ 2 ≤ ENNReal.ofReal (2 ^ (2 * q + 9)) * A * B := by
  rcases eq_or_ne Y 0 with rfl | hY0
  · simp
  lift Y to ℝ≥0 using hY
  lift A to ℝ≥0 using hA
  lift B to ℝ≥0 using hB
  have hy : 0 < (Y : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by simpa using hY0))
  have h' (κ : ℝ) (hκ : 0 < κ) : (Y : ℝ) ^ q ≤ 2 ^ (q + 6) * (Y ^ (q - s) * A) / κ +
      κ * (2 ^ (q + 1) * (Y ^ (q - t) * B)) := by
    have := ENNReal.toReal_mono (by finiteness [hY0]) (h κ hκ)
    rw [ENNReal.toReal_add (by finiteness [hY0]) (by finiteness [hY0])] at this
    simp only [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ (2 : ℝ) ^ (q + 1) * κ by positivity),
      ENNReal.toReal_ofReal (show 0 ≤ (2 : ℝ) ^ (q + 6) * κ⁻¹ by positivity),
      ← ENNReal.toReal_rpow, ENNReal.coe_toReal] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have hsq := Real.sq_le_four_mul_mul_of_forall_le (by positivity) h'
  have e₁ : ((Y : ℝ) ^ q) ^ 2 = Y ^ (q - s) * Y ^ (q - t) * Y ^ 2 := by
    rw [← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_natCast ((Y : ℝ) ^ q) 2, ← Real.rpow_mul hy.le,
      ← Real.rpow_add hy, ← Real.rpow_add hy]
    congr 1
    push_cast
    linarith
  have e₂ : (2 : ℝ) ^ (2 * q + 9) = 4 * 2 ^ (q + 6) * 2 ^ (q + 1) := by
    rw [show 2 * q + 9 = (2 : ℕ) + (q + 6) + (q + 1) by push_cast; ring, Real.rpow_add two_pos,
      Real.rpow_add two_pos, Real.rpow_natCast]
    norm_num
  have hreal : (Y : ℝ) ^ 2 ≤ 2 ^ (2 * q + 9) * A * B := by
    refine le_of_mul_le_mul_left ?_ (show 0 < (Y : ℝ) ^ (q - s) * Y ^ (q - t) by positivity)
    rw [← e₁, e₂]
    exact hsq.trans (le_of_eq (by ring))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow hy.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The relation `1 / a + 1 / b = 2 / q` with `1 ≤ a, b` in terms of real numbers. -/
private theorem exponent_bounds {q : ℝ} {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [ENNReal.HolderTriple a b (ENNReal.ofReal (q / 2))] :
    1 ≤ q ∧ (0 ≤ q * a⁻¹.toReal ∧ q * a⁻¹.toReal ≤ q) ∧
      (0 ≤ q * b⁻¹.toReal ∧ q * b⁻¹.toReal ≤ q) ∧ q * a⁻¹.toReal + q * b⁻¹.toReal = 2 := by
  have ha' : a⁻¹ ≤ 1 := ENNReal.inv_le_one.2 ha
  have hb' : b⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hb
  have hat : a⁻¹ ≠ ∞ := (ha'.trans_lt ENNReal.one_lt_top).ne
  have hbt : b⁻¹ ≠ ∞ := (hb'.trans_lt ENNReal.one_lt_top).ne
  have ha1 : a⁻¹.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha')
  have hb1 : b⁻¹.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hb')
  have hsum : a⁻¹ + b⁻¹ = (ENNReal.ofReal (q / 2))⁻¹ :=
    ENNReal.HolderTriple.inv_add_inv_eq_inv a b _
  have hq0 : 0 < q := by
    by_contra! hq
    rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.inv_zero] at hsum
    exact ENNReal.add_ne_top.2 ⟨hat, hbt⟩ hsum
  have hab : q * a⁻¹.toReal + q * b⁻¹.toReal = 2 := by
    have h := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hat hbt, ENNReal.toReal_inv (ENNReal.ofReal _),
      ENNReal.toReal_ofReal (by positivity), inv_div] at h
    rw [← mul_add, h]
    field_simp
  have ha2 := mul_le_of_le_one_right hq0.le ha1
  have hb2 := mul_le_of_le_one_right hq0.le hb1
  exact ⟨by linarith, ⟨by positivity, ha2⟩, ⟨by positivity, hb2⟩, hab⟩

/-- The exponent `q / (q - q / c)` is conjugate to `c`. -/
private theorem holderTriple_inv_ofReal_sub_div {q : ℝ} (hq : 0 < q) {c : ℝ≥0∞} (hc : 1 ≤ c) :
    ENNReal.HolderTriple (ENNReal.ofReal ((q - q * c⁻¹.toReal) / q))⁻¹ c 1 := by
  have hct : c⁻¹ ≠ ∞ := ((ENNReal.inv_le_one.2 hc).trans_lt ENNReal.one_lt_top).ne
  have h : ENNReal.ofReal ((q - q * c⁻¹.toReal) / q) = 1⁻¹ - c⁻¹ := by
    rw [sub_div, div_self hq.ne', mul_div_cancel_left₀ _ hq.ne',
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hct,
      inv_one]
  rw [h]
  have := ENNReal.HolderTriple.of_le hc
  exact ENNReal.HolderTriple.symm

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
  obtain ⟨hq, ⟨hqα, hqα'⟩, ⟨hqβ, hqβ'⟩, hαβ⟩ := exponent_bounds (q := q) ha hb
  have hq0 : 0 < q := by linarith
  have := holderTriple_inv_ofReal_sub_div hq0 ha
  have := holderTriple_inv_ofReal_sub_div hq0 hb
  set α := a⁻¹.toReal
  set β := b⁻¹.toReal
  set w : E → F := fun x ↦ fderiv ℝ U x v
  set w' : E → F := fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v
  have hw : ContDiff ℝ 1 w := hU.fderiv_apply_const one_add_one_eq_two.le v
  have hw' : Continuous w' := hw.continuous_fderiv_apply_const one_ne_zero v
  have hwc : HasCompactSupport w := hc.fderiv_apply (𝕜 := ℝ) v
  have hYt : eLpNorm w (ENNReal.ofReal q) μ ≠ ∞ :=
    (hw.continuous.memLp_of_hasCompactSupport hwc).eLpNorm_ne_top
  have hAt : eLpNorm U a μ ≠ ∞ := (hU.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top
  have hBt : eLpNorm w' b μ ≠ ∞ :=
    (hw'.memLp_of_hasCompactSupport (hwc.fderiv_apply (𝕜 := ℝ) v)).eLpNorm_ne_top
  set Y := eLpNorm w (ENNReal.ofReal q) μ with hY
  set A := eLpNorm U a μ
  set B := eLpNorm w' b μ
  have hYq : Y ^ q = ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ q) ∂μ := by
    rw [hY, ← eLpNorm_eNorm w hw.continuous.aestronglyMeasurable,
      ← lintegral_rpow_eq_eLpNorm_ofReal_rpow hw.continuous.eNorm.measurable.aemeasurable hq0]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  -- The integrated step and Hölder's inequality, for every scale `κ`.
  have key (κ : ℝ) (hκ : 0 < κ) :
      Y ^ q ≤ ENNReal.ofReal (2 ^ (q + 1) * κ) * (Y ^ (q - q * β) * B) +
        ENNReal.ofReal (2 ^ (q + 6) * κ⁻¹) * (Y ^ (q - q * α) * A) := by
    rw [hYq]
    refine (lintegral_rpow_norm_fderiv_apply_le hU v hq (θ := 1 - q * β)
      (abs_le.2 ⟨by linarith, by linarith⟩) hκ).trans ?_
    rw [show q - 1 + (1 - q * β) = q - q * β by ring,
      show q - 1 - (1 - q * β) = q - q * α by linarith]
    gcongr
    · exact lintegral_ofReal_rpow_norm_mul_enorm_le hw.continuous.aestronglyMeasurable
        hw'.aestronglyMeasurable hq0 (by linarith)
    · exact lintegral_ofReal_rpow_norm_mul_enorm_le hw.continuous.aestronglyMeasurable
        hU.continuous.aestronglyMeasurable hq0 (by linarith)
  exact sq_le_of_forall_rpow_le hYt hAt hBt hαβ key

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The second derivative along a direction is controlled by the full second derivative. -/
private theorem eLpNorm_fderiv_apply_apply_le [SecondCountableTopology E] {U : E → F}
    (hU : ContDiff ℝ 2 U) (v : E) (b : ℝ≥0∞) :
    eLpNorm (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ U y v) x v) b μ ≤
      (‖v‖₊ ^ 2 : ℝ≥0) * eLpNorm (iteratedFDeriv ℝ 2 U) b μ := by
  have hU' : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    ((hU.fderiv_apply_const one_add_one_eq_two.le v).continuous_fderiv_apply_const one_ne_zero
      v).aestronglyMeasurable (.of_forall fun x ↦ ?_) _
  rw [fderiv_clm_apply_const_apply (hU'.differentiable one_ne_zero x), ← NNReal.coe_le_coe]
  push_cast
  rw [← norm_fderiv_fderiv]
  exact (ContinuousLinearMap.le_opNorm₂ _ v v).trans_eq (by ring)

/-- The one-step inequality along a direction with `L^∞` norms throughout. This is the additive
inequality `ContDiff.eLpNorm_fderiv_apply_le` with the optimal parameter. -/
private theorem eLpNorm_top_fderiv_apply_sq_le {U : E → F} (hU : ContDiff ℝ 2 U)
    (hc : HasCompactSupport U) (v : E) :
    eLpNorm (fun x ↦ fderiv ℝ U x v) ∞ μ ^ 2 ≤
      4 * eLpNorm U ∞ μ * ((‖v‖₊ ^ 2 : ℝ≥0) * eLpNorm (iteratedFDeriv ℝ 2 U) ∞ μ) := by
  have hU' : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hD : eLpNorm (fderiv ℝ (fderiv ℝ U)) ∞ μ = eLpNorm (iteratedFDeriv ℝ 2 U) ∞ μ :=
    eLpNorm_congr_norm_ae (hU'.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (hU.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
      (.of_forall fun x ↦ norm_fderiv_fderiv U x)
  have hYt : eLpNorm (fun x ↦ fderiv ℝ U x v) ∞ μ ≠ ∞ :=
    ((hU.fderiv_apply_const one_add_one_eq_two.le v).continuous.memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)).eLpNorm_ne_top
  have hAt : eLpNorm U ∞ μ ≠ ∞ := (hU.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top
  have hBt : eLpNorm (iteratedFDeriv ℝ 2 U) ∞ μ ≠ ∞ :=
    ((hU.continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport
      (hc.iteratedFDeriv 2)).eLpNorm_ne_top
  have h (ε : ℝ) (hε : 0 < ε) := hU.eLpNorm_fderiv_apply_le (mu := μ) (p := ∞) le_top v hε
  rw [hD] at h
  generalize eLpNorm (fun x ↦ fderiv ℝ U x v) ∞ μ = Y at hYt h ⊢
  generalize eLpNorm U ∞ μ = A at hAt h ⊢
  generalize eLpNorm (iteratedFDeriv ℝ 2 U) ∞ μ = B at hBt h ⊢
  lift Y to ℝ≥0 using hYt
  lift A to ℝ≥0 using hAt
  lift B to ℝ≥0 using hBt
  have hreal : (Y : ℝ) ^ 2 ≤ 4 * A * (‖v‖ ^ 2 * B) := by
    refine Real.sq_le_four_mul_mul_of_forall_le Y.coe_nonneg fun ε hε ↦ ?_
    have h' := ENNReal.toReal_mono (by finiteness) (h ε hε)
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
      toReal_eNorm, ENNReal.coe_toReal, ENNReal.toReal_ofReal hε.le,
      ENNReal.toReal_ofReal (inv_nonneg.2 hε.le)] at h'
    exact h'.trans_eq (by ring)
  exact_mod_cast hreal

/-- The one-step inequality along a direction, for all exponents `1 ≤ a, b ≤ ∞`, with a constant
that depends only on the exponent `s`. -/
private theorem exists_eLpNorm_fderiv_apply_sq_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {a b s : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) [ENNReal.HolderTriple a b s] :
    ∃ C : ℝ≥0, ∀ U : E → F, ContDiff ℝ 2 U → HasCompactSupport U → ∀ v : E,
      eLpNorm (fun x ↦ fderiv ℝ U x v) (s * 2) μ ^ 2 ≤ C * eLpNorm U a μ *
        ((‖v‖₊ ^ 2 : ℝ≥0) * eLpNorm (iteratedFDeriv ℝ 2 U) b μ) := by
  rcases eq_or_ne s ∞ with rfl | hs
  · have hab : a⁻¹ + b⁻¹ = 0 := by simpa using ENNReal.HolderTriple.inv_add_inv_eq_inv a b ∞
    obtain ⟨rfl, rfl⟩ : a = ∞ ∧ b = ∞ := by simpa using hab
    exact ⟨4, fun U hU hc v ↦ by simpa using eLpNorm_top_fderiv_apply_sq_le hU hc v⟩
  · obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ s = ENNReal.ofReal (q / 2) :=
      ⟨s.toReal * 2, by positivity, by simp [ENNReal.ofReal_toReal hs]⟩
    refine ⟨(2 ^ (2 * q + 9) : ℝ).toNNReal, fun U hU hc v ↦ ?_⟩
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ two_ne_zero]
    refine (hU.eLpNorm_fderiv_apply_sq_le_of_one_le hc v ha hb).trans ?_
    gcongr
    · exact le_rfl
    · exact eLpNorm_fderiv_apply_apply_le hU v b

/-- If `1 / s = 1 / a + 1 / b` with `1 ≤ a, b`, then `1 ≤ 2 s`. -/
private theorem one_le_mul_two_of_holderTriple {a b s : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [ENNReal.HolderTriple a b s] : 1 ≤ s * 2 := by
  have hs : s⁻¹ ≤ 2 := by
    rw [← ENNReal.HolderTriple.inv_add_inv_eq_inv a b s, ← one_add_one_eq_two]
    exact add_le_add (ENNReal.inv_le_one.2 ha) (ENNReal.inv_le_one.2 hb)
  calc (1 : ℝ≥0∞) = 2⁻¹ * 2 := (ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ s * 2 := by
      gcongr
      exact ENNReal.inv_le_iff_inv_le.1 hs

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
    calc C₀ * eLpNorm U a μ * ((‖e i‖₊ ^ 2 : ℝ≥0) * eLpNorm (iteratedFDeriv ℝ 2 U) b μ)
        = (C₀ * ‖e i‖₊ ^ 2 : ℝ≥0) * eLpNorm U a μ * eLpNorm (iteratedFDeriv ℝ 2 U) b μ := by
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
        refine (eLpNorm_sum_le (one_le_mul_two_of_holderTriple ha hb)).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)
        exact (eLpNorm_norm _ (hD i).aestronglyMeasurable).trans_le (hdir i)
    _ = ((K.toNNReal * Module.finrank ℝ E) ^ 2 * M : ℝ≥0) * eLpNorm U a μ *
          eLpNorm (iteratedFDeriv ℝ 2 U) b μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_pow, ← ENNReal.rpow_natCast (Z ^ (2⁻¹ : ℝ)) 2, ← ENNReal.rpow_mul]
        simp [hZ, ENNReal.ofReal, mul_assoc]

end TauCeti
