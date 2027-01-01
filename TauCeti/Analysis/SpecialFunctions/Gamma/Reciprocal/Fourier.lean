/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.SpecialFunctions.Beta.Cosine
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Horizontal

/-!
# An integral representation of a product of two reciprocal Gamma functions

For complex parameters `u` and `v` with `Re (u + v) > 1`, the product
`1 / (Γ(u) Γ(v))` is `(2π)⁻¹` times the integral of `reciprocalGammaKernel u v` over
`(-π, π)`. Translating the parameters by `-2πw` and `2πw`
gives the Fourier transform of the kernel at frequency `w`, after multiplication by `2π`.
The evaluation uses `Complex.integral_cos_cpow_mul_exp` after the substitution `x = 2t`
and underlies Ramanujan's integral of four reciprocal Gamma functions.

## Main results

* `Complex.inv_Gamma_mul_inv_Gamma_eq_integral_reciprocalGammaKernel`: the integral representation.
* `Complex.integral_reciprocalGammaKernel`: the value of the kernel integral.
* `Complex.inv_Gamma_add_mul_inv_Gamma_sub_eq_integral`: the translated integral representation.
* `Complex.support_reciprocalGammaKernel_subset`, `Complex.hasCompactSupport_reciprocalGammaKernel`
  and `Complex.reciprocalGammaKernel_neg`: support and reflection of the kernel.
* `Complex.integrable_reciprocalGammaKernel`: integrability of the kernel when
  `Re (u + v) > 1`.
* `Complex.fourier_reciprocalGammaKernel`: the Fourier transform of the kernel.
* `Complex.integrable_inv_Gamma_add_mul_inv_Gamma_sub`: integrability of the product of reciprocal
  Gamma functions along the real line when `Re (a + c) > 2`.
* `Complex.integral_inv_Gamma_add_mul_inv_Gamma_sub_mul_cexp`: Fourier inversion for the kernel.

## References

* R. B. Paris, D. Kaminski, *Asymptotics and Mellin-Barnes Integrals*, Cambridge University Press,
  2001, section 3.3.5, equations (3.3.41)–(3.3.42).
* NIST Digital Library of Mathematical Functions, equation 5.12.6,
  <https://dlmf.nist.gov/5.12.E6>.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology FourierTransform

namespace Complex

/-- The extension by zero to the real line of
`(2 cos (x / 2)) ^ (u + v - 2) * exp (i x (u - v) / 2) / Γ(u + v - 1)` on `(-π, π)`. -/
def reciprocalGammaKernel (u v : ℂ) (x : ℝ) : ℂ :=
  if x ∈ Ioo (-π) π then
    ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ (u + v - 2) *
      cexp (I * x * ((u - v) / 2)) / Gamma (u + v - 1)
  else 0

/-- The value of the reciprocal Gamma kernel on its supporting interval. -/
theorem reciprocalGammaKernel_of_mem (u v : ℂ) {x : ℝ} (hx : x ∈ Ioo (-π) π) :
    reciprocalGammaKernel u v x =
      ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ (u + v - 2) *
        cexp (I * x * ((u - v) / 2)) / Gamma (u + v - 1) := by
  simp [reciprocalGammaKernel, hx]

/-- The reciprocal Gamma kernel vanishes outside `(-π, π)`. -/
@[simp]
theorem reciprocalGammaKernel_of_notMem (u v : ℂ) {x : ℝ} (hx : x ∉ Ioo (-π) π) :
    reciprocalGammaKernel u v x = 0 := by
  simp [reciprocalGammaKernel, hx]

/-- The reciprocal Gamma kernel is supported in the open interval `(-π, π)`. -/
theorem support_reciprocalGammaKernel_subset (u v : ℂ) :
    Function.support (reciprocalGammaKernel u v) ⊆ Ioo (-π) π := by
  intro x hx
  by_contra h
  exact hx (reciprocalGammaKernel_of_notMem u v h)

/-- The reciprocal Gamma kernel has compact support. -/
theorem hasCompactSupport_reciprocalGammaKernel (u v : ℂ) :
    HasCompactSupport (reciprocalGammaKernel u v) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -π) (b := π)) fun x hx ↦ ?_
  exact Function.notMem_support.mp fun h ↦
    hx (Ioo_subset_Icc_self (support_reciprocalGammaKernel_subset u v h))

/-- Reflecting the argument of the reciprocal Gamma kernel swaps its two parameters. -/
@[simp]
theorem reciprocalGammaKernel_neg (u v : ℂ) (x : ℝ) :
    reciprocalGammaKernel u v (-x) = reciprocalGammaKernel v u x := by
  have hmem : -x ∈ Ioo (-π) π ↔ x ∈ Ioo (-π) π := by
    simp only [mem_Ioo]
    constructor <;> intro hx <;> exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  by_cases hx : x ∈ Ioo (-π) π
  · have hx' : -x ∈ Ioo (-π) π := hmem.mpr hx
    rw [reciprocalGammaKernel_of_mem _ _ hx', reciprocalGammaKernel_of_mem _ _ hx,
      show v + u = u + v by ring, neg_div, Real.cos_neg]
    congr 3
    push_cast
    ring
  · have hx' : -x ∉ Ioo (-π) π := fun h ↦ hx (hmem.mp h)
    simp [hx, hx']

/-- The integral of the reciprocal Gamma kernel is its integral over the support interval. -/
theorem integral_reciprocalGammaKernel_eq_setIntegral_Ioo (u v : ℂ) :
    (∫ x : ℝ, reciprocalGammaKernel u v x) = ∫ x in Ioo (-π) π,
      reciprocalGammaKernel u v x := by
  rw [← integral_indicator measurableSet_Ioo,
    Set.indicator_eq_self.mpr (support_reciprocalGammaKernel_subset u v)]

private lemma reciprocalGammaKernel_eq_cos_half_cpow_mul_exp (u v : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (-π) π) :
    reciprocalGammaKernel u v x =
      (2 : ℂ) ^ (u + v - 2) *
        ((Real.cos (x / 2) : ℂ) ^ (u + v - 2) *
          cexp (I * (2 * ((u - v) / 2)) * (x / 2 : ℝ))) / Gamma (u + v - 1) := by
  rw [reciprocalGammaKernel_of_mem _ _ hx, ofReal_mul,
    ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_ofNat, mul_assoc]
  congr 3
  push_cast
  ring_nf

/-- **Integral representation of a product of reciprocal Gamma functions.** If
`Re (u + v) > 1`, then `1 / (Γ(u) Γ(v))` is the normalized integral of
`reciprocalGammaKernel u v`. -/
theorem inv_Gamma_mul_inv_Gamma_eq_integral_reciprocalGammaKernel {u v : ℂ} (h : 1 < (u + v).re) :
    (Gamma u)⁻¹ * (Gamma v)⁻¹ = (2 * (π : ℂ))⁻¹ * ∫ x : ℝ,
        reciprocalGammaKernel u v x := by
  let α := u + v - 2
  let w := (u - v) / 2
  have ha : 0 < (α + 1).re := by
    dsimp only [α]
    simp only [add_re, sub_re, one_re] at h ⊢
    norm_num
    linarith
  have he := (integral_cos_cpow_mul_exp ha (2 * w)).2
  rw [add_sub_cancel_right] at he
  have hu : (α + 1 + 2 * w + 1) / 2 = u := by dsimp [α, w]; ring
  have hv : (α + 1 - 2 * w + 1) / 2 = v := by dsimp [α, w]; ring
  rw [hu, hv] at he
  have hΓ : Gamma (α + 1) ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have htwo : (2 : ℂ) ^ α * 2 ^ (-(α + 1)) = (2 : ℂ)⁻¹ := by
    rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
      show α + -(α + 1) = -1 by ring, cpow_neg, cpow_one]
  rw [integral_reciprocalGammaKernel_eq_setIntegral_Ioo]
  have hk : (∫ x in Ioo (-π) π, reciprocalGammaKernel u v x) =
      ∫ x in Ioo (-π) π, (2 : ℂ) ^ α *
        ((Real.cos (x / 2) : ℂ) ^ α * cexp (I * (2 * w) * (x / 2 : ℝ))) /
          Gamma (α + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have harg : α + 1 = u + v - 1 := by dsimp [α]; ring
    rw [harg, reciprocalGammaKernel_eq_cos_half_cpow_mul_exp _ _ hx]
  rw [hk, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div
      (fun t : ℝ ↦ (Real.cos t : ℂ) ^ α * cexp (I * (2 * w) * t))
      (by norm_num : (2 : ℝ) ≠ 0), neg_div, real_smul, he]
  have hnorm :
      (2 * (π : ℂ))⁻¹ *
        ((2 : ℂ) ^ α * ((2 : ℂ) *
          (2 * π * Gamma (α + 1) * 2 ^ (-(α + 1)) * (Gamma u)⁻¹ * (Gamma v)⁻¹)) /
          Gamma (α + 1)) =
      ((2 * (π : ℂ))⁻¹ * (2 * π)) * ((Gamma (α + 1))⁻¹ * Gamma (α + 1)) *
        (2 * ((2 : ℂ) ^ α * 2 ^ (-(α + 1)))) * ((Gamma u)⁻¹ * (Gamma v)⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  norm_num only [ofReal_ofNat]
  rw [hnorm, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hπ), inv_mul_cancel₀ hΓ, htwo]
  norm_num

/-- If the sum of the parameters has real part greater than one, the integral of the
reciprocal Gamma kernel is `2π` times the product of the reciprocal Gamma values. -/
theorem integral_reciprocalGammaKernel {u v : ℂ} (h : 1 < (u + v).re) :
    (∫ x : ℝ, reciprocalGammaKernel u v x) =
      2 * (π : ℂ) * ((Gamma u)⁻¹ * (Gamma v)⁻¹) := by
  have hπ : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [inv_Gamma_mul_inv_Gamma_eq_integral_reciprocalGammaKernel h, ← mul_assoc,
    mul_inv_cancel₀ hπ, one_mul]

/-- Shifting the parameters to `u + t` and `v - t` multiplies the kernel at `x` by
`exp (i x t)`. -/
theorem reciprocalGammaKernel_add_sub (u v : ℂ) (t : ℂ) (x : ℝ) :
    reciprocalGammaKernel (u + t) (v - t) x =
      reciprocalGammaKernel u v x * cexp (I * x * t) := by
  by_cases hx : x ∈ Ioo (-π) π
  · simp only [reciprocalGammaKernel_of_mem _ _ hx]
    rw [show u + t + (v - t) = u + v by ring,
      show I * x * ((u + t - (v - t)) / 2) = I * x * ((u - v) / 2) + I * x * t by ring,
      exp_add]
    ring
  · simp [hx]

private noncomputable def cosCutoff (x : ℝ) : ℝ :=
  if x ∈ Icc (-π) π then 2 * Real.cos (x / 2) else 0

private lemma continuous_cosCutoff : Continuous cosCutoff := by
  refine continuous_if (fun x hx ↦ ?_) (by fun_prop) (by fun_prop)
  -- The continuity criterion for piecewise functions gives membership in the frontier,
  -- but `frontier_Icc` needs that membership before it can rewrite the hypothesis.
  change x ∈ frontier (Icc (-π) π) at hx
  rw [frontier_Icc (by linarith [Real.pi_pos])] at hx
  rcases hx with hx | hx
  · subst hx; simp [neg_div]
  · obtain rfl : x = π := Set.mem_singleton_iff.mp hx
    simp

/-- The reciprocal Gamma kernel is continuous when `Re (u + v) > 2`. -/
theorem continuous_reciprocalGammaKernel {u v : ℂ} (h : 2 < (u + v).re) :
    Continuous (reciprocalGammaKernel u v) := by
  have heq : reciprocalGammaKernel u v = fun x ↦
      ((cosCutoff x : ℝ) : ℂ) ^ (u + v - 2) *
        cexp (I * x * ((u - v) / 2)) / Gamma (u + v - 1) := by
    funext x
    have hne : u + v - 2 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [add_re, sub_re, zero_re] at this h
      norm_num at this
      linarith
    by_cases hx : x ∈ Ioo (-π) π
    · have hx' : x ∈ Icc (-π) π := Ioo_subset_Icc_self hx
      simp only [reciprocalGammaKernel_of_mem _ _ hx, cosCutoff, ite_eq_left hx']
    · rw [reciprocalGammaKernel_of_notMem _ _ hx]
      have hq0 : cosCutoff x = 0 := by
        dsimp [cosCutoff]
        split_ifs with hx'
        · have hends : x ∈ ({-π, π} : Set ℝ) := by
            rw [← Icc_sdiff_Ioo_same (by linarith [Real.pi_pos])]
            exact ⟨hx', hx⟩
          simp only [mem_insert_iff, mem_singleton_iff] at hends
          rcases hends with rfl | rfl <;> simp [neg_div]
        · rfl
      simp [hq0, zero_cpow hne]
  rw [heq]
  have hpos : 0 < (u + v - 2).re := by
    simp only [add_re] at h
    simp only [sub_re]
    norm_num
    linarith
  have hcont : Continuous (fun x : ℝ ↦ ((cosCutoff x : ℝ) : ℂ) ^ (u + v - 2)) :=
    (continuous_ofReal_cpow_const hpos).comp continuous_cosCutoff
  exact (hcont.mul (by fun_prop)).div_const _

/-- The reciprocal Gamma kernel is integrable when `Re (u + v) > 1`. -/
theorem integrable_reciprocalGammaKernel {u v : ℂ} (h : 1 < (u + v).re) :
    Integrable (reciprocalGammaKernel u v) := by
  let α := u + v - 2
  let w := (u - v) / 2
  have ha : 0 < (α + 1).re := by
    dsimp only [α]
    simp only [add_re, sub_re, one_re] at h ⊢
    norm_num
    linarith
  have hi := (integral_cos_cpow_mul_exp ha (2 * w)).1
  rw [add_sub_cancel_right] at hi
  have hs : IntervalIntegrable
      (fun x : ℝ ↦ (Real.cos (x / 2) : ℂ) ^ α * cexp (I * (2 * w) * (x / 2 : ℝ)))
      volume (-π) π := by
    have hm := hi.comp_mul_right (c := (2 : ℝ)⁻¹)
    rw [show -(π / 2) / (2 : ℝ)⁻¹ = -π by ring,
      show (π / 2) / (2 : ℝ)⁻¹ = π by ring] at hm
    simpa only [div_eq_mul_inv] using hm
  rw [← Set.indicator_eq_self.mpr (support_reciprocalGammaKernel_subset u v),
    integrable_indicator_iff measurableSet_Ioo]
  have hs' := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by linarith [Real.pi_pos])).mp hs
  refine ((hs'.const_mul ((2 : ℂ) ^ α)).div_const (Gamma (u + v - 1))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (reciprocalGammaKernel_eq_cos_half_cpow_mul_exp u v hx).symm

/-- If `Re (a + c) > 2`, the product `1 / (Γ(a + t) Γ(c - t))` is integrable over the real
line. -/
theorem integrable_inv_Gamma_add_mul_inv_Gamma_sub {a c : ℂ} (h : 2 < (a + c).re) :
    Integrable (fun t : ℝ ↦ (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) := by
  let R := ‖a‖ + ‖c‖
  obtain ⟨C, _, hb⟩ := exists_norm_inv_Gamma_add_mul_inv_Gamma_sub_le R
  let T := 2 * (R + 1) + 2
  have hcont : Continuous (fun t : ℝ ↦ (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) :=
    (differentiable_one_div_Gamma.continuous.comp (by fun_prop)).mul
      (differentiable_one_div_Gamma.continuous.comp (by fun_prop))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  obtain ⟨M, hM, hbound⟩ := TauCeti.exists_integrable_bound_of_central_of_rpow
    (T := T) (K := K) (C := C) (p := 1 - (a + c).re)
    (by dsimp [T, R]; linarith [norm_nonneg a, norm_nonneg c]) (by linarith)
  refine hM.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ hbound _ t ?_ ?_)
  · intro ht
    exact hK t (abs_le.mp ht)
  · intro ht
    have ha : ‖a‖ ≤ R := by dsimp [R]; linarith [norm_nonneg c]
    have hc : ‖c‖ ≤ R := by dsimp [R]; linarith [norm_nonneg a]
    exact hb a c ha hc t ht

/-- If `Re (a + c) > 1`, for a complex shift `t`,
`1 / (Γ(a + t) Γ(c - t))` is `(2π)⁻¹` times the integral of
`reciprocalGammaKernel a c` against `exp (i x t)`. -/
theorem inv_Gamma_add_mul_inv_Gamma_sub_eq_integral {a c : ℂ} (h : 1 < (a + c).re) (t : ℂ) :
    (Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹ = (2 * (π : ℂ))⁻¹ *
      ∫ x : ℝ, reciprocalGammaKernel a c x * cexp (I * x * t) := by
  have h' : 1 < (a + t + (c - t)).re := by convert h using 2; ring
  rw [inv_Gamma_mul_inv_Gamma_eq_integral_reciprocalGammaKernel h']
  simp_rw [reciprocalGammaKernel_add_sub]

/-- For `Re (a + c) > 1`, the Fourier transform of the reciprocal Gamma kernel at `w`
is `2π` times the reciprocal Gamma product with parameter shifts `-2πw` and `2πw`. -/
theorem fourier_reciprocalGammaKernel {a c : ℂ} (h : 1 < (a + c).re) (w : ℝ) :
    𝓕 (reciprocalGammaKernel a c) w =
      (2 * (π : ℂ)) * ((Gamma (a + ((-(2 * π) * w : ℝ) : ℂ)))⁻¹ *
        (Gamma (c - ((-(2 * π) * w : ℝ) : ℂ)))⁻¹) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    inv_Gamma_add_mul_inv_Gamma_sub_eq_integral h, ← mul_assoc]
  have hπ : (2 * (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_inv_cancel₀ hπ, one_mul]
  congr 1
  funext x
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- For `Re (a + c) > 2`, integrating the shifted reciprocal Gamma product against
`exp (i y t)` gives the kernel at `-y`. -/
theorem integral_inv_Gamma_add_mul_inv_Gamma_sub_mul_cexp {a c : ℂ}
    (h : 2 < (a + c).re) (y : ℝ) :
    (∫ t : ℝ, ((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) * cexp (I * y * t)) =
      reciprocalGammaKernel a c (-y) := by
  let F := reciprocalGammaKernel a c
  have h1 : 1 < (a + c).re := by linarith
  have hF : Integrable F := integrable_reciprocalGammaKernel h1
  have h2π : (-(2 * π) : ℝ) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hFF : Integrable (𝓕 F) := by
    have heq : 𝓕 F = fun w ↦ (2 * (π : ℂ)) *
      ((Gamma (a + ((-(2 * π) * w) : ℝ)))⁻¹ * (Gamma (c - ((-(2 * π) * w) : ℝ)))⁻¹) :=
      funext (fun w ↦ fourier_reciprocalGammaKernel h1 w)
    rw [heq]
    exact ((integrable_inv_Gamma_add_mul_inv_Gamma_sub h).comp_mul_left' h2π).const_mul _
  have hinv := hF.fourierInv_fourier_eq hFF
    ((continuous_reciprocalGammaKernel h).continuousAt (x := -y))
  rw [show reciprocalGammaKernel a c (-y) = 𝓕⁻ (𝓕 F) (-y) from hinv.symm,
    Real.fourierInv_eq']
  simp_rw [F, fourier_reciprocalGammaKernel h1, smul_eq_mul]
  let H : ℝ → ℂ := fun t ↦ ((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) * cexp (I * y * t)
  have hscale := Measure.integral_comp_mul_left H (-(2 * π))
  have heq : (fun w : ℝ ↦
      cexp (↑(2 * π * (inner ℝ w (-y))) * I) * ((2 * (π : ℂ)) *
        ((Gamma (a + ((-(2 * π) * w) : ℝ)))⁻¹ * (Gamma (c - ((-(2 * π) * w) : ℝ)))⁻¹))) =
      fun w ↦ (2 * (π : ℂ)) * H (-(2 * π) * w) := by
    funext w
    have hi : (inner ℝ w (-y)) = w * -y := by simp [mul_comm]
    rw [hi]
    dsimp [H]
    have hexp : ((2 * π * (w * -y) : ℝ) : ℂ) * I =
        I * y * ((-(2 * π) * w : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp]
    ring
  rw [heq, integral_const_mul, hscale]
  have habs : |(-(2 * π) : ℝ)⁻¹| = (2 * π)⁻¹ := by
    rw [inv_neg, abs_neg, abs_of_pos (by positivity)]
  rw [habs, real_smul]
  push_cast
  have hπ : (2 * (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]

end Complex
