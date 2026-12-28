/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries

/-!
# Integrals against the weight `(1 − t²)^s` on `[0, 1]`

For a complex exponent `s` with `Re s > −1` the weight `(1 − t²)^s` is integrable on `[0, 1]`,
and its moments are Beta integrals:

`∫₀¹ (1 − t²)^s t^m dt = Γ((m + 1)/2) Γ(s + 1) / (2 Γ((m + 1)/2 + s + 1))`.

These are the integrals behind Poisson's integrals for Bessel-type functions (with
`s = ν − 1/2`), which are computed by integrating a power series term by term.

This file uses the substitution `x = t²` from
`TauCeti.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts` and `t = cos θ` from
`TauCeti.MeasureTheory.Function.Jacobian.OneDim`.

## Main results

* `Complex.intervalIntegrable_one_sub_sq_cpow`: integrability of `(1 − t²)^s` on `[0, 1]`.
* `Complex.integral_one_sub_sq_cpow_mul_pow`, `Complex.integral_one_sub_sq_cpow_mul_pow_odd`:
  the moments, through `Complex.betaIntegral`.
* `Complex.hasSum_integral_one_sub_sq_cpow_mul`: term-by-term integration against the weight of
  an absolutely convergent power series on `[0, 1]`.
* `Complex.integral_one_sub_sq_cpow_mul_eq_integral_sin`: the trigonometric form
  `∫₀¹ (1 − t²)^s f(t) dt = ∫₀^{π/2} f(cos θ) (sin θ)^{2s+1} dθ`.
* `Complex.integral_one_sub_sq_cpow_neg_half_mul_comp`: substitution of `u² = 1 − t²`
  for the weight `t / √(1 − t²)`.

Adapted from `DLMF/Struve/Poisson.lean` in lean-DLMF (<https://github.com/bjbraams/lean-DLMF>),
where the weight is `(1 − t²)^{ν−1/2}`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Nat Real Interval

namespace Complex

/-- For `Re s > −1` the weight `(1 − t²)^s` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_one_sub_sq_cpow {s : ℂ} (hs : -1 < s.re) :
    IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ s) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) : ℂ) ^ s) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_cpow' (a := 1) (b := 0) hs).comp_sub_left 1
  have h2 : ContinuousOn (fun t : ℝ => ((1 + t : ℝ) : ℂ) ^ s) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    refine ContinuousAt.continuousWithinAt ?_
    have hmem : ((1 + t : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by linarith [ht.1])
    exact (continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt.cpow
      continuousAt_const hmem
  refine (h1.mul_continuousOn h2).congr_uIoo fun t ht => ?_
  rw [uIoo_of_le zero_le_one] at ht
  simp only
  rw [← ofReal_mul_cpow (by linarith [ht.2])]
  push_cast
  ring_nf

/-- The moments of the weight `(1 − t²)^s` on `[0, 1]`, for `Re s > −1`:
`∫₀¹ (1 − t²)^s t^m dt = Γ((m + 1)/2) Γ(s + 1) / (2 Γ((m + 1)/2 + s + 1))`. -/
theorem integral_one_sub_sq_cpow_mul_pow {s : ℂ} (hs : -1 < s.re) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ m =
      Gamma ((m + 1) / 2) * Gamma (s + 1) / (2 * Gamma ((m + 1) / 2 + (s + 1))) := by
  have hu : 0 < ((m + 1) / 2 : ℂ).re := by
    simp only [div_ofNat_re, add_re, natCast_re, one_re]
    positivity
  have hv : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hsq := TauCeti.intervalIntegral.integral_two_mul_smul_comp_sq le_rfl zero_le_one
    (fun x : ℝ => (x : ℂ) ^ ((m + 1) / 2 - 1 : ℂ) * (1 - (x : ℂ)) ^ (s + 1 - 1))
  rw [zero_pow two_ne_zero, one_pow] at hsq
  rw [mul_comm (2 : ℂ), ← div_div, ← betaIntegral_eq_Gamma_mul_div _ _ hu hv,
    betaIntegral, ← hsq, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_
  have hw : (t : ℂ) * ((t ^ 2 : ℝ) : ℂ) ^ ((m + 1) / 2 - 1 : ℂ) = (t : ℂ) ^ m := by
    rw [ofReal_mul_ofReal_sq_cpow ht.1, show 2 * (((m : ℂ) + 1) / 2 - 1) + 1 = m by ring,
      cpow_natCast]
  rw [← hw, add_sub_cancel_right, real_smul]
  push_cast
  ring

/-- The odd moments of the weight `(1 − t²)^s` on `[0, 1]`, for `Re s > −1`:
`∫₀¹ (1 − t²)^s t^{2k+1} dt = k! Γ(s + 1) / (2 Γ(k + s + 2))`. -/
theorem integral_one_sub_sq_cpow_mul_pow_odd {s : ℂ} (hs : -1 < s.re) (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ (2 * k + 1) =
      k ! * Gamma (s + 1) / (2 * Gamma (k + s + 2)) := by
  rw [integral_one_sub_sq_cpow_mul_pow hs, show (((2 * k + 1 : ℕ) : ℂ) + 1) / 2 = k + 1 by
    push_cast; ring, Gamma_nat_eq_factorial, show (k : ℂ) + 1 + (s + 1) = k + s + 2 by ring]

/-- Term-by-term integration against the weight `(1 − t²)^s`, `Re s > −1`: if
`f(t) = ∑ₖ cₖ t^{pₖ}` on `[0, 1]` (an unconditional sum, so that `∑ₖ ‖cₖ‖ < ∞`), then
`∫₀¹ (1 − t²)^s f(t) dt = ∑ₖ cₖ ∫₀¹ (1 − t²)^s t^{pₖ} dt`. -/
theorem hasSum_integral_one_sub_sq_cpow_mul {s : ℂ} (hs : -1 < s.re) {c : ℕ → ℂ}
    (p : ℕ → ℕ) {f : ℝ → ℂ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun k => c k * (t : ℂ) ^ p k) (f t)) :
    HasSum (fun k => c k * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * (t : ℂ) ^ p k)
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * f t) := by
  simpa only [mul_comm, id_eq] using
    (intervalIntegrable_one_sub_sq_cpow hs).hasSum_integral_pow_mul
      continuousOn_id p (by simpa only [uIcc_of_le zero_le_one, id_eq] using hf)

/-- The trigonometric form of an integral against the weight `(1 − t²)^s` (the substitution
`t = cos θ`): `∫₀¹ (1 − t²)^s f(t) dt = ∫₀^{π/2} f(cos θ) (sin θ)^{2s+1} dθ`. -/
theorem integral_one_sub_sq_cpow_mul_eq_integral_sin (s : ℂ) (f : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ s * f t =
      ∫ θ in (0 : ℝ)..π / 2, f (Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * s + 1) := by
  rw [intervalIntegral.integral_zero_one_eq_integral_sin_smul_comp_cos]
  refine intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun θ hθ => ?_
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have h1 : 1 - ((Real.cos θ : ℝ) : ℂ) ^ 2 = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
    rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ] ]
    push_cast
    ring
  rw [h1, real_smul, ← ofReal_mul_ofReal_sq_cpow hsin]
  ring

/-- The substitution `s = cos θ`, `u = sin θ`: for every `G`,
`∫₀¹ (1 − s²)^{−1/2} s G(1 − s²) ds = ∫₀¹ G(u²) du`. -/
theorem integral_one_sub_sq_cpow_neg_half_mul_comp (G : ℝ → ℂ) :
    ∫ s in (0 : ℝ)..1, (1 - (s : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) * (s * G (1 - s ^ 2)) =
      ∫ u in (0 : ℝ)..1, G (u ^ 2) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ => Real.sin θ • G (Real.cos θ ^ 2)) (π / 2) (a := 0) (b := π / 2)
  simp only [sub_self, sub_zero, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at h
  rw [integral_one_sub_sq_cpow_mul_eq_integral_sin, show (2 * (-(1 / 2)) + 1 : ℂ) = 0 by norm_num,
    intervalIntegral.integral_zero_one_eq_integral_sin_smul_comp_cos, ← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [real_smul, cpow_zero, mul_one, ← Real.sin_sq]

/-- For `x ≥ 0`, the Poisson integral at order one of a kernel bounded by `M` has norm at most
a constant times `M x`. -/
theorem exists_norm_poisson_one_le :
    ∃ C : ℝ, ∀ {x M : ℝ} {k : ℝ → ℂ}, 0 ≤ x → (∀ t ∈ Icc (0 : ℝ) 1, ‖k t‖ ≤ M) →
      ‖2 * ((x : ℂ) / 2) ^ (1 : ℂ) * ((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹ *
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ ((1 : ℂ) - 1 / 2) * k t‖ ≤ C * (M * x) := by
  set w : ℝ → ℂ := fun t => (1 - (t : ℂ) ^ 2) ^ ((1 : ℂ) - 1 / 2)
  have hw : IntervalIntegrable w volume 0 1 := intervalIntegrable_one_sub_sq_cpow (by norm_num)
  refine ⟨‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * ∫ t in (0 : ℝ)..1, ‖w t‖,
    fun {x M k} hx hM => ?_⟩
  have hint : ‖∫ t in (0 : ℝ)..1, w t * k t‖ ≤ ∫ t in (0 : ℝ)..1, M * ‖w t‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun t ht => ?_) (hw.norm.const_mul M)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hint
  have h2 : ‖2 * ((x : ℂ) / 2) ^ (1 : ℂ)‖ = x := by
    rw [cpow_one, mul_div_cancel₀ _ two_ne_zero, norm_real, Real.norm_of_nonneg hx]
  rw [norm_mul, norm_mul, h2]
  calc x * ‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * ‖∫ t in (0 : ℝ)..1, w t * k t‖
      ≤ x * ‖((√π : ℂ) * Gamma (1 + 1 / 2))⁻¹‖ * (M * ∫ t in (0 : ℝ)..1, ‖w t‖) := by gcongr
    _ = _ := by ring

end Complex
