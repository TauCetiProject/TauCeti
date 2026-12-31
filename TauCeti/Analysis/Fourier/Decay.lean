/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.Deriv.Integrable
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Decay of Fourier transforms and Fourier coefficients of smooth functions

A smooth compactly supported function is a Schwartz function, so its Fourier transform is again a
Schwartz function and therefore decays faster than every negative power of `‖v‖`. This file records
that decay in the elementary form `‖v‖ ^ k * ‖𝓕 f v‖ ≤ C`, which is the shape a Fourier transform
is used in when it weights a comparison test. Without smoothness or compact support, integrating by
parts `N` times gives the explicit bound `(2π ‖w‖) ^ N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖` when the
derivatives below order `N` are differentiable and those up to order `N` are integrable. On the
real line, combined with the Riemann–Lebesgue lemma, the same hypotheses give the little-o decay
`𝓕 g (u) = o(|u| ^ (-N))`. The file also records the angular-frequency form
`∫ exp(-i ⟪v, ξ⟫) f v dv = 𝓕 f ((2π)⁻¹ ξ)` of the Fourier transform, whose integrand is
integrable whenever `f` is.

The periodic analogue concerns Fourier coefficients on `AddCircle T`. Integrating by parts over a
period, with no boundary term by periodicity, multiplies the `n`-th Fourier coefficient by
`2πin / T` for each derivative. A `C^k` function on the circle therefore has Fourier coefficients
of size `O(|n| ^ (-k))`. This is what makes smooth functions act boundedly, by multiplication, on
the Fourier-coefficient Sobolev spaces of the circle. A function extending holomorphically to a
strip around the real axis has exponentially decaying Fourier coefficients, by Cauchy's theorem.

## Main declarations

* `TauCeti.exists_norm_pow_mul_norm_fourier_le`: for every exponent `k`, the Fourier transform of a
  smooth compactly supported function on a finite-dimensional real inner product space satisfies
  `‖v‖ ^ k * ‖𝓕 f v‖ ≤ C` for some `C > 0`.
* `TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le`: the same decay with the weight
  `(1 + ‖v‖) ^ k`.
* `TauCeti.norm_fourier_le_integral_norm_half_period_translate_sub`: for integrable `f` and
  `w ≠ 0`, `‖𝓕 f w‖ ≤ ½ ∫ ‖f (v + h) - f v‖` with `h` of length `(2 ‖w‖)⁻¹`.
* `TauCeti.exists_norm_fourier_le_mul_one_add_norm_sq_rpow`: if the `L¹` distance between `f` and
  its translate by `h` is `O(‖h‖ ^ α)`, then `‖𝓕 f w‖ ≤ K (1 + ‖w‖²) ^ (-α / 2)`.
* `TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv`: if derivatives below order `N`
  are differentiable and those up to order `N` are integrable, then
  `(2π ‖w‖) ^ N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖`.
* `TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset`: if `f` is `C^N`, its closed
  support `tsupport f` is contained in any set `S` of finite outer volume and its derivatives of
  order at most `N` are bounded by `C`, then `(1 + ‖w‖) ^ N ‖𝓕 f w‖ ≤ 2 ^ N C vol(S)`.
* `TauCeti.integrable_norm_pow_mul_norm_fourier_of_tsupport_subset`,
  `TauCeti.integral_norm_pow_mul_norm_fourier_le_of_tsupport_subset`: under the same hypotheses
  with `N = r + n + 1`, `n = dim V`, the moment `‖w‖ ^ r ‖𝓕 f w‖` is integrable, with integral at
  most `2 ^ N C vol(S) ∫ (1 + ‖w‖) ^ (-(n + 1))`.
* `TauCeti.norm_fourier_le_of_tsupport_subset`: the same bound when the derivatives are bounded by
  `C ⟨2π w⟩ ^ m` at the frequency `w`, in the form `‖𝓕 f w‖ ≤ C' ⟨w⟩ ^ (|m| - N)`.
* `TauCeti.exists_norm_fourier_le_of_tsupport_subset`: for a family `f i w` with closed supports
  in one set of finite volume and derivatives of every order bounded by `B_p ⟨2π w⟩ ^ m`, the
  uniform bound `‖𝓕 (f i w) w‖ ≤ C ⟨w⟩ ^ (-r)` with `r` larger than the dimension.
* `TauCeti.isLittleO_fourier_inv_pow_cocompact`: on `ℝ`, if the derivatives of `g` below order
  `n` are differentiable and those of order at most `n` are integrable, then
  `𝓕 g (u) = o(|u| ^ (-n))` as `u → ±∞`.
* `ContDiff.one_add_sq_mul_norm_fourier_le`: `(1 + ξ²) ‖𝓕 f ξ‖ ≤ ∫ ‖f‖ + (4π²)⁻¹ ∫ ‖f''‖` for a
  `C²` function `f` on `ℝ` with `f''` integrable.
* `ContDiff.integrable_deriv_of_norm_le_div_one_add_sq`,
  `ContDiff.one_add_sq_mul_norm_fourier_le_of_norm_le`: if `f` is `C²` on `ℝ`, and `‖f t‖` and
  `‖f'' t‖` are at most `A / (1 + t²)`, then `f'` is integrable and
  `(1 + ξ²) ‖𝓕 f ξ‖ ≤ (π + 1 / (4π)) A`.
* `TauCeti.fourier_fderiv_apply`: the Fourier transform of the directional derivative `∂_v f` of an
  integrable differentiable function with integrable derivative is `2πi ⟪w, v⟫ 𝓕 f w`.
* `TauCeti.integral_exp_smul_eq_fourier`: the integral `∫ exp(-i ⟪v, ξ⟫) f v dv` in angular
  frequency is the Fourier transform `𝓕 f ((2π)⁻¹ ξ)`.
* `TauCeti.integrable_exp_neg_inner_smul`: multiplying an integrable function by the phase
  `exp(-i ⟪v, ξ⟫)` keeps it integrable.
* `TauCeti.norm_exp_neg_inner_mul_I` and `TauCeti.hasLineDerivAt_exp_neg_inner_mul_I`: the phase
  `exp(-i ⟪v, ξ⟫)` has norm `1`, and its derivative along `w` is `-i ⟪w, ξ⟫ exp(-i ⟪v, ξ⟫)`.
* `TauCeti.integral_exp_smul_eq_of_hasLineDerivAt`: integration by parts against the phase, if
  `g'` is the derivative of `g` along `w`, then
  `∫ exp(-i ⟪v, ξ⟫) g' v dv = i ⟪w, ξ⟫ ∫ exp(-i ⟪v, ξ⟫) g v dv`.
* `TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le`: if `f : AddCircle T → ℂ` is `C^k` as a
  periodic function on `ℝ`, then `|n| ^ k * ‖fourierCoeff f n‖ ≤ C` for some `C`.
* `TauCeti.summable_fourierCoeff_of_contDiff`: a `C²` function on the circle has summable Fourier
  coefficients, and `TauCeti.summable_fourierCoeffOn_circleMap_of_contDiff` states this for
  `θ ↦ φ(e^{iθ})` on `[0, 2π]`.
* `TauCeti.hasSum_integral_cexp_mul_mul_cexp_of_contDiff`: a `C²` function `φ : ℝ → ℂ` with
  `φ(x + T) = e(ν) φ(x)` is the sum `∑_{n ∈ ℤ} c_{ν + n} e((ν + n)x/T)` of its twisted Fourier
  series, with `c_μ = T⁻¹ ∫₀^T e(-μt/T) φ(t) dt`.
* `TauCeti.periodic_cexp_two_pi_mul_I_mul_div`: the Fourier monomial `z ↦ e^{2πinz/T}` on `ℂ` is
  `T`-periodic.
* `TauCeti.integral_eq_integral_add_mul_I_of_differentiableOn_strip`: the integral over a period of
  a periodic function holomorphic on a strip `|Im z| ≤ |y|` is unchanged by shifting the line of
  integration to `Im z = y`.
* `Function.Periodic.intervalIntegral_comp_add_eq_of_differentiable`: for an entire periodic
  function, the integral over a period of the line `ℝ + w` does not depend on `w : ℂ`.
* `TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip`: if `f : AddCircle T → ℂ` extends to a
  periodic function holomorphic and bounded by `M` on the strip `|Im z| ≤ δ`, then
  `‖fourierCoeff f n‖ ≤ M e^{-2π |n| δ / T}`.
-/

public section

open scoped ContDiff FourierTransform

namespace TauCeti

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}

/-- The Fourier transform of a smooth compactly supported function decays faster than every power
of `‖v‖⁻¹`, because it is a Schwartz function. -/
theorem exists_norm_pow_mul_norm_fourier_le (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f)
    (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v : V, ‖v‖ ^ k * ‖𝓕 f v‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (𝓕 (hsupp.toSchwartzMap hf) : SchwartzMap V E).decay k 0
  refine ⟨C, hC0, fun v ↦ ?_⟩
  have hcoe0 : ⇑(hsupp.toSchwartzMap hf) = f := by
    ext u
    simp
  have h := hC v
  rwa [norm_iteratedFDeriv_zero, SchwartzMap.fourier_coe, hcoe0] at h

/-- The Fourier transform of a smooth compactly supported function decays faster than every power
of `(1 + ‖v‖)⁻¹`, because it is a Schwartz function. -/
theorem exists_one_add_norm_pow_mul_norm_fourier_le (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (k : ℕ) : ∃ C : ℝ, ∀ v : V, (1 + ‖v‖) ^ k * ‖𝓕 f v‖ ≤ C := by
  have hcoe : ⇑(hsupp.toSchwartzMap hf) = f := funext (hsupp.toSchwartzMap_toFun hf)
  let g : SchwartzMap V E := 𝓕 (hsupp.toSchwartzMap hf)
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) g,
    fun v ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl g v
  rwa [norm_iteratedFDeriv_zero, SchwartzMap.fourier_coe, hcoe] at h

open MeasureTheory in
open scoped RealInnerProductSpace in
/-- **The Fourier transform is bounded by an `L¹` translation difference.** For an integrable `f`
and a frequency `w ≠ 0`, `‖𝓕 f w‖ ≤ ½ ∫ ‖f (v + h) - f v‖ dv` for the translation
`h = (2 ‖w‖²)⁻¹ w`, a vector of length `(2 ‖w‖)⁻¹` with `⟪h, w⟫ = 1 / 2`. -/
theorem norm_fourier_le_integral_norm_half_period_translate_sub (hf : Integrable f) {w : V}
    (hw : w ≠ 0) : ‖𝓕 f w‖ ≤ 2⁻¹ * ∫ v, ‖f (v + (2 * ‖w‖ ^ 2)⁻¹ • w) - f v‖ := by
  rw [Real.fourier_eq, fourierIntegral_eq_half_sub_half_period_translate hw hf, norm_smul]
  simp only [one_div, norm_inv, Complex.norm_ofNat]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun v ↦ ?_))
  simp [norm_sub_rev]

open MeasureTheory in
/-- **Fourier decay from an `L¹` modulus of continuity.** If the `L¹` distance between an
integrable `f` and its translate by `h` is at most `C ‖h‖ ^ α` for `‖h‖ ≤ 1`, then the Fourier
transform of `f` decays like `⟨w⟩ ^ (-α)`: `‖𝓕 f w‖ ≤ K (1 + ‖w‖²) ^ (-α / 2)` for some `K`. -/
theorem exists_norm_fourier_le_mul_one_add_norm_sq_rpow (hf : Integrable f) {C α : ℝ}
    (hC : ∀ h : V, ‖h‖ ≤ 1 → ∫ v, ‖f (v + h) - f v‖ ≤ C * ‖h‖ ^ α) :
    ∃ K, ∀ w : V, ‖𝓕 f w‖ ≤ K * (1 + ‖w‖ ^ 2) ^ (-α / 2) := by
  set A := ∫ v, ‖f v‖
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  rcases le_or_gt α 0 with hα | hα
  · -- For `α ≤ 0` the weight is at least `1`, and `‖𝓕 f‖ ≤ ‖f‖₁` suffices.
    refine ⟨A, fun w ↦ (Real.norm_fourier_le_integral_norm f w).trans ?_⟩
    exact le_mul_of_one_le_right hA (Real.one_le_rpow (by nlinarith [norm_nonneg w])
      (by linarith))
  refine ⟨max (A * 2 ^ (α / 2)) (max C 0 / 2), fun w ↦ ?_⟩
  have hw1 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · -- Low frequencies: `‖𝓕 f w‖ ≤ ‖f‖₁` and `(1 + ‖w‖²) ^ (-α / 2) ≥ 2 ^ (-α / 2)`.
    have h2 : (2 : ℝ) ^ (-α / 2) ≤ (1 + ‖w‖ ^ 2) ^ (-α / 2) :=
      Real.rpow_le_rpow_of_nonpos hw1 (by nlinarith [norm_nonneg w]) (by linarith)
    calc ‖𝓕 f w‖ ≤ A := Real.norm_fourier_le_integral_norm f w
      _ = A * 2 ^ (α / 2) * 2 ^ (-α / 2) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, neg_div, add_neg_cancel, Real.rpow_zero,
            mul_one]
      _ ≤ max (A * 2 ^ (α / 2)) (max C 0 / 2) * (1 + ‖w‖ ^ 2) ^ (-α / 2) := by
          gcongr
          exact le_max_left _ _
  · -- High frequencies: translate by `h` of length `(2 ‖w‖)⁻¹ ≤ 1`, and use
    -- `(2 ‖w‖)⁻² ≤ (1 + ‖w‖²)⁻¹` for `‖w‖ ≥ 1`.
    have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
    obtain ⟨h, hdef⟩ : ∃ h : V, h = (2 * ‖w‖ ^ 2)⁻¹ • w := ⟨_, rfl⟩
    have hh : ‖h‖ = ((2 * ‖w‖) ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (2 * ‖w‖) 2, ← Real.rpow_mul (by positivity), hdef, norm_smul,
        norm_inv, Real.norm_of_nonneg (by positivity)]
      norm_num [Real.rpow_neg_one]
      field_simp
    have hh1 : ‖h‖ ≤ 1 :=
      hh ▸ Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
    have hhα : ‖h‖ ^ α ≤ (1 + ‖w‖ ^ 2) ^ (-α / 2) := by
      have hexp : -1 / 2 * α = -α / 2 := by ring
      rw [hh, ← Real.rpow_mul (by positivity), hexp]
      exact Real.rpow_le_rpow_of_nonpos hw1 (by nlinarith) (by linarith)
    calc ‖𝓕 f w‖ ≤ 2⁻¹ * ∫ v, ‖f (v + h) - f v‖ :=
          hdef ▸ norm_fourier_le_integral_norm_half_period_translate_sub hf hw0
      _ ≤ 2⁻¹ * (max C 0 * ‖h‖ ^ α) := by
          gcongr
          exact (hC h hh1).trans (by gcongr; exact le_max_left _ _)
      _ ≤ 2⁻¹ * (max C 0 * (1 + ‖w‖ ^ 2) ^ (-α / 2)) := by gcongr
      _ = max C 0 / 2 * (1 + ‖w‖ ^ 2) ^ (-α / 2) := by ring
      _ ≤ max (A * 2 ^ (α / 2)) (max C 0 / 2) * (1 + ‖w‖ ^ 2) ^ (-α / 2) := by
          gcongr
          exact le_max_right _ _

open MeasureTheory Real in
/-- **Integration by parts.** If the derivatives of `f` below order `N` are differentiable
and its derivatives of order at most `N` are integrable, then
`(2π ‖w‖) ^ N ‖𝓕 f w‖ ≤ ∫ ‖D^N f‖`. -/
theorem pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv {N : ℕ}
    (hf : ∀ n < N, Differentiable ℝ (iteratedFDeriv ℝ n f))
    (hf' : ∀ n ≤ N, Integrable (iteratedFDeriv ℝ n f)) (w : V) :
    (2 * π * ‖w‖) ^ N * ‖𝓕 f w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ N f v‖ := by
  have key := congrFun (Real.fourier_iteratedFDeriv_of_differentiable hf hf') w
  have hle : ‖𝓕 (iteratedFDeriv ℝ N f) w (fun _ ↦ w)‖ ≤
      (∫ v, ‖iteratedFDeriv ℝ N f v‖) * ‖w‖ ^ N := by
    refine ((𝓕 (iteratedFDeriv ℝ N f) w).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    exact Real.norm_fourier_le_integral_norm _ _
  have heq : ‖𝓕 (iteratedFDeriv ℝ N f) w (fun _ ↦ w)‖ =
      (2 * π * ‖w‖) ^ N * ‖𝓕 f w‖ * ‖w‖ ^ N := by
    rw [key, VectorFourier.fourierPowSMulRight_apply]
    simp only [neg_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
      norm_pow, norm_neg, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pi_pos, Complex.norm_I, mul_one]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)]
    ring
  rcases eq_or_ne (‖w‖ ^ N) 0 with h | h
  · obtain ⟨hw, hN⟩ := pow_eq_zero_iff'.mp h
    rw [hw, mul_zero, zero_pow hN, zero_mul]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  · exact le_of_mul_le_mul_right (heq ▸ hle) (lt_of_le_of_ne (by positivity) (Ne.symm h))

open MeasureTheory Real in
/-- **Explicit decay of the Fourier transform.** If `f` is `C^N`, its closed support `tsupport f`
is contained in any set `S` of finite outer volume, and its derivatives of order at most `N` are
bounded by `C`, then
`(1 + ‖w‖) ^ N ‖𝓕 f w‖ ≤ 2 ^ N * (C * vol(S))`. The constant depends on `f` only through `C`
and `S`, so the bound is uniform over families of functions with common such data. -/
theorem one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset {N : ℕ} (hf : ContDiff ℝ N f)
    {S : Set V} (hS' : volume S ≠ ⊤) (hfS : tsupport f ⊆ S) {C : ℝ}
    (hC : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C) (w : V) :
    (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ 2 ^ N * (C * volume.real S) := by
  have hC0 : 0 ≤ C := (norm_nonneg (iteratedFDeriv ℝ 0 f 0)).trans
    (hC 0 (Nat.zero_le _) 0)
  have hT : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  have hT' : volume (tsupport f) ≠ ⊤ := measure_ne_top_of_subset hfS hS'
  suffices h : (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ 2 ^ N * (C * volume.real (tsupport f)) by
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (measureReal_mono hfS hS') hC0) (by positivity))
  have hbound (p : ℕ) (hp : p ≤ N) (x : V) :
      ‖iteratedFDeriv ℝ p f x‖ ≤ (tsupport f).indicator (fun _ ↦ C) x := by
    by_cases hx : x ∈ tsupport f
    · simpa [hx] using hC p hp x
    · rw [Set.indicator_of_notMem hx, Function.notMem_support.1
        fun h ↦ hx (support_iteratedFDeriv_subset p h), norm_zero]
  have hind : Integrable ((tsupport f).indicator fun _ ↦ C) := (integrable_indicator_iff hT).2
    (integrableOn_const hT')
  have hint : ∀ p ≤ N, Integrable (iteratedFDeriv ℝ p f) := fun p hp ↦
    hind.mono' (hf.continuous_iteratedFDeriv (by exact_mod_cast hp)).aestronglyMeasurable
      (ae_of_all _ (hbound p hp))
  have hle : ∀ p ≤ N, ∫ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C * volume.real (tsupport f) := fun p hp ↦ by
    refine (integral_mono (hint p hp).norm hind (hbound p hp)).trans_eq ?_
    rw [integral_indicator_const _ hT, smul_eq_mul, mul_comm]
  have h0 : ‖𝓕 f w‖ ≤ C * volume.real (tsupport f) :=
    (norm_fourier_le_integral_norm f w).trans (by simpa using hle 0 (Nat.zero_le _))
  rcases le_total ‖w‖ 1 with hw | hw
  · have h2 : (1 + ‖w‖) ^ N ≤ 2 ^ N := by gcongr; linarith
    exact mul_le_mul h2 h0 (norm_nonneg _) (by positivity)
  · have hN := (pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv
      (fun n hn ↦ hf.differentiable_iteratedFDeriv (by exact_mod_cast hn)) hint w).trans
      (hle N le_rfl)
    calc (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ (2 * ‖w‖) ^ N * ‖𝓕 f w‖ := by
          gcongr
          linarith
      _ = 2 ^ N * (‖w‖ ^ N * ‖𝓕 f w‖) := by ring
      _ ≤ 2 ^ N * ((2 * π * ‖w‖) ^ N * ‖𝓕 f w‖) := by
          gcongr
          nlinarith [two_le_pi]
      _ ≤ 2 ^ N * (C * volume.real (tsupport f)) := by gcongr

open MeasureTheory Real in
/-- **Fourier decay with a frequency-dependent bound.** If `f` is `C^N`, its closed support
`tsupport f` is contained in a set `S` of finite outer volume, and its derivatives of order at most
`N` are bounded by `C ⟨2π w⟩ ^ m`, then
`‖𝓕 f w‖ ≤ 2 ^ N C vol(S) (2π) ^ |m| ⟨w⟩ ^ (|m| - N)`. This is the form needed for a family of
functions indexed by a frequency `w`, such as rescaled slices of an amplitude, whose derivatives
grow like a power of `⟨2π w⟩`. -/
theorem norm_fourier_le_of_tsupport_subset {N : ℕ} (hf : ContDiff ℝ N f) {S : Set V}
    (hS' : volume S ≠ ⊤) (hfS : tsupport f ⊆ S) {C m : ℝ} (w : V)
    (hC : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C * (1 + ‖(2 * π) • w‖ ^ 2) ^ (m / 2)) :
    ‖𝓕 f w‖ ≤ 2 ^ N * C * volume.real S * (2 * π) ^ |m| *
      (1 + ‖w‖ ^ 2) ^ (-((N : ℝ) - |m|) / 2) := by
  have h := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS' hfS hC w
  have hw : (1 + ‖w‖ ^ 2) ^ ((N : ℝ) / 2) ≤ (1 + ‖w‖) ^ N := by
    simpa using one_add_norm_sq_rpow_le_one_add_norm_rpow w (Nat.cast_nonneg (α := ℝ) N)
  have h2π : (1 + ‖(2 * π) • w‖ ^ 2) ^ (m / 2) ≤ (2 * π) ^ |m| * (1 + ‖w‖ ^ 2) ^ (|m| / 2) := by
    refine (one_add_norm_smul_sq_rpow_le (by nlinarith [two_le_pi]) m w).trans ?_
    gcongr
    · nlinarith [sq_nonneg ‖w‖]
    · linarith [le_abs_self m]
  have hsplit : (1 + ‖w‖ ^ 2) ^ (|m| / 2) * (1 + ‖w‖ ^ 2) ^ (-(N : ℝ) / 2) =
      (1 + ‖w‖ ^ 2) ^ (-((N : ℝ) - |m|) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  have hF : ‖𝓕 f w‖ ≤
      2 ^ N * (C * (1 + ‖(2 * π) • w‖ ^ 2) ^ (m / 2) * volume.real S) *
        (1 + ‖w‖ ^ 2) ^ (-(N : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by rw [mul_comm]; exact h)
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0 (Nat.zero_le N) 0))
    (by positivity)
  calc ‖𝓕 f w‖
      ≤ 2 ^ N * (C * ((2 * π) ^ |m| * (1 + ‖w‖ ^ 2) ^ (|m| / 2)) * volume.real S) *
          (1 + ‖w‖ ^ 2) ^ (-(N : ℝ) / 2) := hF.trans (by gcongr)
    _ = 2 ^ N * C * volume.real S * (2 * π) ^ |m| *
          ((1 + ‖w‖ ^ 2) ^ (|m| / 2) * (1 + ‖w‖ ^ 2) ^ (-(N : ℝ) / 2)) := by ring
    _ = _ := by rw [hsplit]

open MeasureTheory in
/-- The pointwise bound behind `TauCeti.integral_norm_pow_mul_norm_fourier_le_of_tsupport_subset`:
with `r + n + 1` bounded derivatives, `n = dim V`, the weighted transform `‖w‖ ^ r ‖𝓕 f w‖` is at
most `2 ^ (r + n + 1) C vol(S)` times the integrable weight `(1 + ‖w‖) ^ (-(n + 1))`. -/
private theorem norm_pow_mul_norm_fourier_le_of_tsupport_subset {r : ℕ}
    (hf : ContDiff ℝ (r + Module.finrank ℝ V + 1) f) {S : Set V} (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) {C : ℝ}
    (hC : ∀ p ≤ r + Module.finrank ℝ V + 1, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C) (w : V) :
    ‖w‖ ^ r * ‖𝓕 f w‖ ≤ 2 ^ (r + Module.finrank ℝ V + 1) * (C * volume.real S) *
      (1 + ‖w‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
  have h := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS' hfS hC w
  have hw : 0 < 1 + ‖w‖ := by positivity
  have hpow : (1 + ‖w‖) ^ ((Module.finrank ℝ V : ℝ) + 1) = (1 + ‖w‖) ^ (Module.finrank ℝ V + 1) :=
    by exact_mod_cast Real.rpow_natCast (1 + ‖w‖) (Module.finrank ℝ V + 1)
  rw [Real.rpow_neg hw.le, hpow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖w‖ ^ r * ‖𝓕 f w‖ * (1 + ‖w‖) ^ (Module.finrank ℝ V + 1)
      ≤ (1 + ‖w‖) ^ r * ‖𝓕 f w‖ * (1 + ‖w‖) ^ (Module.finrank ℝ V + 1) := by
        gcongr
        linarith
    _ = (1 + ‖w‖) ^ (r + Module.finrank ℝ V + 1) * ‖𝓕 f w‖ := by ring
    _ ≤ _ := h

open MeasureTheory in
/-- **Integrable moments of the Fourier transform.** If `f` is `C^(r + n + 1)`, `n = dim V`, its
closed support is contained in a set `S` of finite outer volume and its derivatives of order at
most `r + n + 1` are bounded, then the moment `w ↦ ‖w‖ ^ r ‖𝓕 f w‖` of its Fourier transform is
integrable. -/
theorem integrable_norm_pow_mul_norm_fourier_of_tsupport_subset {r : ℕ}
    (hf : ContDiff ℝ (r + Module.finrank ℝ V + 1) f) {S : Set V} (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) {C : ℝ}
    (hC : ∀ p ≤ r + Module.finrank ℝ V + 1, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C) :
    Integrable fun w : V ↦ ‖w‖ ^ r * ‖𝓕 f w‖ := by
  have hmeas : AEStronglyMeasurable (𝓕 f) volume := by
    by_cases hfi : Integrable f
    · exact hfi.continuous_fourier.aestronglyMeasurable
    · rw [Real.fourier_eq_zero_of_not_integrable hfi]
      exact aestronglyMeasurable_const
  refine ((integrable_one_add_norm (μ := (volume : Measure V)) (r := (Module.finrank ℝ V : ℝ) + 1)
    (by linarith)).const_mul (2 ^ (r + Module.finrank ℝ V + 1) * (C * volume.real S))).mono'
    ((continuous_norm.pow r).aestronglyMeasurable.mul hmeas.norm) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS' hfS hC w

open MeasureTheory in
/-- **Moments of the Fourier transform.** If `f` is `C^(r + n + 1)`, `n = dim V`, its closed
support is contained in a set `S` of finite outer volume and its derivatives of order at most
`r + n + 1` are bounded by `C`, then
`∫ ‖w‖ ^ r ‖𝓕 f w‖ dw ≤ 2 ^ (r + n + 1) C vol(S) ∫ (1 + ‖w‖) ^ (-(n + 1)) dw`. The constant
depends on `f` only through `C` and `S`, so the bound is uniform over families of functions with
common such data. -/
theorem integral_norm_pow_mul_norm_fourier_le_of_tsupport_subset {r : ℕ}
    (hf : ContDiff ℝ (r + Module.finrank ℝ V + 1) f) {S : Set V} (hS' : volume S ≠ ⊤)
    (hfS : tsupport f ⊆ S) {C : ℝ}
    (hC : ∀ p ≤ r + Module.finrank ℝ V + 1, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C) :
    ∫ w, ‖w‖ ^ r * ‖𝓕 f w‖ ≤ 2 ^ (r + Module.finrank ℝ V + 1) * (C * volume.real S) *
      ∫ w : V, (1 + ‖w‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_norm_pow_mul_norm_fourier_of_tsupport_subset hf hS' hfS hC)
    ((integrable_one_add_norm (by linarith)).const_mul _)
    (norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS' hfS hC)

open MeasureTheory Real in
/-- **Uniform Fourier decay of a family.** Let `f i w` be smooth functions with closed supports in
a set `S` of finite outer volume, indexed by `i` and a frequency `w`. If for every order `p` their
derivatives of order `p` are bounded on `S` by `B_p ⟨2π w⟩ ^ m`, uniformly in `i` and `w`, then
their Fourier transforms at `w` are bounded by `C ⟨w⟩ ^ (-r)`, uniformly in `i`, for some `r`
larger than the dimension, so that the bound is integrable in `w`. -/
theorem exists_norm_fourier_le_of_tsupport_subset {ι : Type*} {f : ι → V → V → E}
    (hf : ∀ i w, ContDiff ℝ ∞ (f i w)) {S : Set V} (hS : volume S ≠ ⊤)
    (hfS : ∀ i w, tsupport (f i w) ⊆ S) {m : ℝ}
    (hB : ∀ p : ℕ, ∃ B : ℝ, ∀ i w, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ p (f i w) x‖ ≤ B * (1 + ‖(2 * π) • w‖ ^ 2) ^ (m / 2)) :
    ∃ C r : ℝ, (Module.finrank ℝ V : ℝ) < r ∧ ∀ i w,
      ‖𝓕 (f i w) w‖ ≤ C * (1 + ‖w‖ ^ 2) ^ (-r / 2) := by
  choose B hB using hB
  set N : ℕ := ⌈|m|⌉₊ + Module.finrank ℝ V + 1
  set B' := ∑ p ∈ Finset.range (N + 1), max (B p) 0
  refine ⟨2 ^ N * B' * volume.real S * (2 * π) ^ |m|, N - |m|, ?_, fun i w ↦ ?_⟩
  · simp only [N]
    push_cast
    linarith [Nat.le_ceil |m|]
  refine norm_fourier_le_of_tsupport_subset ((hf i w).of_le (by exact_mod_cast le_top)) hS
    (hfS i w) w fun p hp x ↦ ?_
  by_cases hx : x ∈ S
  · exact (hB p i w x hx).trans (mul_le_mul_of_nonneg_right ((le_max_left _ 0).trans
      (Finset.single_le_sum (f := fun p ↦ max (B p) 0) (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hp)))) (by positivity))
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦
      hx (hfS i w (tsupport_iteratedFDeriv_subset p h)), norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun p _ ↦ le_max_right _ _) (by positivity)

open MeasureTheory Real in
open scoped RealInnerProductSpace in
/-- **The Fourier transform of a directional derivative.** For an integrable differentiable
function `f` with integrable derivative, the Fourier transform of `x ↦ ∂_v f(x)` at `w` is
`2πi ⟪w, v⟫ 𝓕 f w`. -/
theorem fourier_fderiv_apply (hf : Integrable f) (h'f : Differentiable ℝ f)
    (hf' : Integrable (fderiv ℝ f)) (v w : V) :
    𝓕 (fun x ↦ fderiv ℝ f x v) w = ((2 * π * Complex.I * ⟪w, v⟫ : ℂ)) • 𝓕 f w := by
  rw [← Real.fourier_continuousLinearMap_apply hf', Real.fourier_fderiv hf h'f hf']
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, smul_neg, neg_smul, neg_neg]
  rw [← Complex.coe_smul, smul_smul, innerSL_apply_apply]

open Real in
open scoped RealInnerProductSpace in
/-- The Fourier transform in angular frequency: `∫ exp(-i ⟪v, ξ⟫) f v dv = 𝓕 f ((2π)⁻¹ ξ)`. -/
theorem integral_exp_smul_eq_fourier (f : V → E) (ξ : V) :
    ∫ v, Complex.exp (-(⟪v, ξ⟫ * Complex.I)) • f v = 𝓕 f ((2 * π)⁻¹ • ξ) := by
  rw [Real.fourier_eq']
  congr 1 with v
  rw [inner_smul_right]
  congr 2
  push_cast
  field_simp

open MeasureTheory in
open scoped RealInnerProductSpace in
/-- Multiplying an integrable function by the phase `exp(-i ⟪v, ξ⟫)` keeps it integrable. -/
theorem integrable_exp_neg_inner_smul (hf : Integrable f) (ξ : V) :
    Integrable fun v ↦ Complex.exp (-(⟪v, ξ⟫ * Complex.I)) • f v :=
  hf.norm.mono' ((by fun_prop : Continuous fun v : V ↦
    Complex.exp (-(⟪v, ξ⟫ * Complex.I))).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun v ↦ by simp [norm_smul, Complex.norm_exp])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
open scoped RealInnerProductSpace in
/-- The phase factor `exp(-i ⟪v, ξ⟫)` has norm `1`. -/
theorem norm_exp_neg_inner_mul_I (v ξ : V) : ‖Complex.exp (-(⟪v, ξ⟫ * Complex.I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
open scoped RealInnerProductSpace in
/-- The phase `v ↦ exp(-i ⟪v, ξ⟫)` has derivative `-i ⟪w, ξ⟫ exp(-i ⟪v, ξ⟫)` along `w`. -/
theorem hasLineDerivAt_exp_neg_inner_mul_I (v ξ w : V) :
    HasLineDerivAt ℝ (fun v : V ↦ Complex.exp (-(⟪v, ξ⟫ * Complex.I)))
      (-(⟪w, ξ⟫ * Complex.I) * Complex.exp (-(⟪v, ξ⟫ * Complex.I))) v w := by
  have h : HasDerivAt (fun t : ℝ ↦ -((⟪v, ξ⟫ : ℂ) * Complex.I) + (t : ℂ) * -(⟪w, ξ⟫ * Complex.I))
      (-(⟪w, ξ⟫ * Complex.I)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-((⟪w, ξ⟫ : ℂ) * Complex.I))
      ).const_add (-((⟪v, ξ⟫ : ℂ) * Complex.I))
  have hfun : (fun t : ℝ ↦ Complex.exp (-(⟪v + t • w, ξ⟫ * Complex.I))) =
      fun t : ℝ ↦ Complex.exp (-((⟪v, ξ⟫ : ℂ) * Complex.I) + (t : ℂ) * -(⟪w, ξ⟫ * Complex.I)) := by
    ext t
    rw [inner_add_left, real_inner_smul_left]
    push_cast
    ring_nf
  rw [HasLineDerivAt, hfun]
  convert h.cexp using 1
  simp [mul_comm]

open MeasureTheory in
open scoped RealInnerProductSpace in
/-- **Integration by parts against the phase.** If `g'` is the derivative of `g` along `w`, and
`g` and `g'` are integrable, then
`∫ exp(-i ⟪v, ξ⟫) g'(v) dv = i ⟪w, ξ⟫ ∫ exp(-i ⟪v, ξ⟫) g(v) dv`. -/
theorem integral_exp_smul_eq_of_hasLineDerivAt {g g' : V → E} {w : V} (hg : Integrable g)
    (hg' : Integrable g') (hgd : ∀ v, HasLineDerivAt ℝ g (g' v) v w) (ξ : V) :
    ∫ v, Complex.exp (-(⟪v, ξ⟫ * Complex.I)) • g' v =
      (⟪w, ξ⟫ * Complex.I) • ∫ v, Complex.exp (-(⟪v, ξ⟫ * Complex.I)) • g v := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ) (μ := volume)
    (f := fun v : V ↦ Complex.exp (-(⟪v, ξ⟫ * Complex.I)))
    (f' := fun v ↦ -(⟪w, ξ⟫ * Complex.I) * Complex.exp (-(⟪v, ξ⟫ * Complex.I)))
    (g := g) (g' := g')
    (by simpa only [ContinuousLinearMap.lsmul_apply, mul_smul, Pi.smul_def] using
      (integrable_exp_neg_inner_smul hg ξ).smul (-(⟪w, ξ⟫ * Complex.I) : ℂ))
    (by simpa only [ContinuousLinearMap.lsmul_apply] using integrable_exp_neg_inner_smul hg' ξ)
    (by simpa only [ContinuousLinearMap.lsmul_apply] using integrable_exp_neg_inner_smul hg ξ)
    (fun v _ ↦ hasLineDerivAt_exp_neg_inner_mul_I v ξ w) (fun v _ ↦ hgd v)
  simp only [ContinuousLinearMap.lsmul_apply, mul_smul, integral_smul] at h
  rw [h, neg_smul, neg_neg]

open Asymptotics Filter MeasureTheory Real in
/-- **Riemann–Lebesgue with derivatives.** If the derivatives of `g : ℝ → E` below order `n` are
differentiable and those of order at most `n` are integrable, then its Fourier transform is
`o(|u| ^ (-n))` as `u → ±∞`. -/
theorem isLittleO_fourier_inv_pow_cocompact {g : ℝ → E} {n : ℕ}
    (hg : ∀ k < n, Differentiable ℝ (iteratedDeriv k g))
    (hg' : ∀ k ≤ n, Integrable (iteratedDeriv k g)) :
    𝓕 g =o[cocompact ℝ] fun u ↦ (u ^ n)⁻¹ := by
  have h := Real.zero_at_infty_fourier (iteratedDeriv n g)
  -- integrate by parts `n` times
  rw [fourier_iteratedDeriv_of_differentiable hg hg'] at h
  have hb : (fun u : ℝ ↦ ((2 * π * Complex.I * u) ^ n)⁻¹) =O[cocompact ℝ] fun u ↦ (u ^ n)⁻¹ :=
    .of_bound ((2 * π) ^ n)⁻¹ (.of_forall fun u ↦ le_of_eq (by
      simp [mul_pow, abs_of_pos pi_pos, mul_comm]))
  refine ((hb.smul_isLittleO ((isLittleO_one_iff ℝ).2 h)).trans_isBigO
    ((isBigO_refl _ _).congr_left fun u ↦ (mul_one _).symm)).congr' ?_ .rfl
  filter_upwards [(hasBasis_cocompact.mem_iff).2 ⟨{0}, isCompact_singleton, subset_rfl⟩] with u hu
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (by simpa [pi_ne_zero] using hu)), one_smul]

section SecondDerivative

open MeasureTheory Real

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : ℝ → F}

private theorem integrable_div_one_add_sq (A : ℝ) : Integrable fun t : ℝ ↦ A / (1 + t ^ 2) := by
  simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul A

/-- A `C²` function on the line with `‖f t‖` and `‖f'' t‖` at most `A / (1 + t²)` is integrable, and
so is its second derivative. -/
private theorem integrable_and_integrable_iteratedDeriv_two {f : ℝ → G} (hf : ContDiff ℝ 2 f)
    {A : ℝ} (h₀ : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2))
    (h₂ : ∀ t, ‖iteratedDeriv 2 f t‖ ≤ A / (1 + t ^ 2)) :
    Integrable f ∧ Integrable (iteratedDeriv 2 f) :=
  ⟨(integrable_div_one_add_sq A).mono' hf.continuous.aestronglyMeasurable (.of_forall h₀),
    (integrable_div_one_add_sq A).mono' (hf.continuous_iteratedDeriv 2 le_rfl).aestronglyMeasurable
      (.of_forall h₂)⟩

/-- If `f` is `C²` on the line, and `‖f t‖` and `‖f'' t‖` are at most `A / (1 + t²)` for every `t`,
then `f'` is integrable. -/
theorem _root_.ContDiff.integrable_deriv_of_norm_le_div_one_add_sq {f : ℝ → G} (hf : ContDiff ℝ 2 f)
    {A : ℝ} (h₀ : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2))
    (h₂ : ∀ t, ‖iteratedDeriv 2 f t‖ ≤ A / (1 + t ^ 2)) :
    Integrable (deriv f) :=
  have ⟨hfi, hfi''⟩ := integrable_and_integrable_iteratedDeriv_two hf h₀ h₂
  hf.integrable_deriv_of_integrable_iteratedDeriv_two hfi hfi''

/-- **Quadratic Fourier decay of `C²` functions.** If `f` is `C²` on the line and `f''` is
integrable, then `(1 + ξ²) ‖𝓕 f ξ‖ ≤ ∫ ‖f‖ + (4π²)⁻¹ ∫ ‖f''‖`. Mathlib's
`Real.one_add_sq_mul_norm_fourier_le` also assumes `f` and `f'` integrable. Neither is needed: if
`f` is not integrable then `𝓕 f` is `0`, and if it is, so is `f'`. -/
theorem _root_.ContDiff.one_add_sq_mul_norm_fourier_le (hf : ContDiff ℝ 2 f)
    (hfi'' : Integrable (iteratedDeriv 2 f)) (ξ : ℝ) :
    (1 + ξ ^ 2) * ‖𝓕 f ξ‖ ≤ (∫ t, ‖f t‖) + (4 * π ^ 2)⁻¹ * ∫ t, ‖iteratedDeriv 2 f t‖ := by
  by_cases hfi : Integrable f
  swap
  · rw [Real.fourier_eq_zero_of_not_integrable hfi, Pi.zero_apply, norm_zero, mul_zero]
    positivity
  refine Real.one_add_sq_mul_norm_fourier_le hf (fun k hk ↦ ?_) ξ
  interval_cases k
  · simpa using hfi
  · simpa using hf.integrable_deriv_of_integrable_iteratedDeriv_two hfi hfi''
  · exact hfi''

/-- **Quadratic Fourier decay from pointwise bounds.** If `f` is `C²` on the line, and `‖f t‖` and
`‖f'' t‖` are at most `A / (1 + t²)` for every `t`, then `(1 + ξ²) ‖𝓕 f ξ‖ ≤ (π + 1 / (4π)) A` for
every `ξ`. See Kontorovich, Tao et al., *Prime Number Theorem And ...*, Lemma 3.1.7. -/
theorem _root_.ContDiff.one_add_sq_mul_norm_fourier_le_of_norm_le (hf : ContDiff ℝ 2 f) {A : ℝ}
    (h₀ : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2)) (h₂ : ∀ t, ‖iteratedDeriv 2 f t‖ ≤ A / (1 + t ^ 2))
    (ξ : ℝ) : (1 + ξ ^ 2) * ‖𝓕 f ξ‖ ≤ (π + 1 / (4 * π)) * A := by
  have hA := integrable_div_one_add_sq A
  have hint : ∫ t : ℝ, A / (1 + t ^ 2) = A * π := by
    simp [div_eq_mul_inv, integral_const_mul]
  obtain ⟨hfi, hfi''⟩ := integrable_and_integrable_iteratedDeriv_two hf h₀ h₂
  calc (1 + ξ ^ 2) * ‖𝓕 f ξ‖
      ≤ (∫ t, ‖f t‖) + (4 * π ^ 2)⁻¹ * ∫ t, ‖iteratedDeriv 2 f t‖ :=
        hf.one_add_sq_mul_norm_fourier_le hfi'' ξ
    _ ≤ A * π + (4 * π ^ 2)⁻¹ * (A * π) := by
        rw [← hint]
        gcongr ?_ + _ * ?_
        exacts [integral_mono hfi.norm hA h₀, integral_mono hfi''.norm hA h₂]
    _ = (π + 1 / (4 * π)) * A := by field_simp

end SecondDerivative

section Circle

open Complex
open scoped Real Interval

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
/-- A uniform bound on the `k`-th derivative of a periodic function gives an explicit
`k`-th-power bound on its Fourier coefficients over one period. -/
theorem abs_pow_mul_norm_fourierCoeffOn_le {w : ℝ} (hw : 0 < w)
    {p : ℝ → ℂ} (hp : Function.Periodic p w) {k : ℕ} (hsmooth : ContDiff ℝ k p)
    {S : ℝ} (hderiv : ∀ x ∈ Set.Ioc (0 : ℝ) w, ‖iteratedDeriv k p x‖ ≤ S) (n : ℤ) :
    |(n : ℝ)| ^ k * ‖AddCircle.fourierCoeffOn hw p n‖ ≤ (w / (2 * π)) ^ k * S := by
  have hbound := norm_fourierCoeffOn_le hw hderiv n
  have hrel := fourierCoeffOn_iteratedDeriv (hT := ⟨hw⟩) hsmooth hp 0 n (j := k) le_rfl
  simp only [zero_add] at hrel
  rw [hrel, norm_mul, norm_pow] at hbound
  have hnorm : ‖(2 * π * I * n / w : ℂ)‖ = 2 * π * |(n : ℝ)| / w := by
    simp [abs_of_pos hw]
  rw [hnorm, div_pow, mul_pow] at hbound
  calc
    |(n : ℝ)| ^ k * ‖AddCircle.fourierCoeffOn hw p n‖ =
        w ^ k / (2 * π) ^ k *
          ((2 * π) ^ k * |(n : ℝ)| ^ k / w ^ k *
            ‖AddCircle.fourierCoeffOn hw p n‖) := by field_simp [hw.ne', Real.pi_ne_zero]
    _ ≤ w ^ k / (2 * π) ^ k * S := by gcongr
    _ = (w / (2 * π)) ^ k * S := by rw [div_pow]

/-- **Decay of the Fourier coefficients of a `C^k` function on the circle.** If a function on
`AddCircle T` is `C^k` as a periodic function on `ℝ`, then `|n| ^ k * ‖fourierCoeff f n‖` is
bounded. -/
theorem exists_abs_pow_mul_norm_fourierCoeff_le {f : AddCircle T → ℂ} {k : ℕ}
    (hf : ContDiff ℝ k fun x : ℝ ↦ f x) :
    ∃ C, ∀ n : ℤ, |(n : ℝ)| ^ k * ‖AddCircle.fourierCoeff f n‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + T)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv k le_rfl).continuousOn
  refine ⟨(T / (2 * π)) ^ k * M, fun n ↦ ?_⟩
  rw [fourierCoeff_eq_fourierCoeffOn 0]
  simpa only [zero_add] using abs_pow_mul_norm_fourierCoeffOn_le hT.out
    (p := fun x : ℝ ↦ f x) (fun x ↦ by simp) hf
    (fun x hx ↦ hM x (by simpa only [zero_add] using Set.Ioc_subset_Icc_self hx)) n

/-- **A `C²` function on the circle has summable Fourier coefficients**, since they are
`O(n⁻²)` (`exists_abs_pow_mul_norm_fourierCoeff_le`). -/
theorem summable_fourierCoeff_of_contDiff {f : AddCircle T → ℂ}
    (hf : ContDiff ℝ 2 fun x : ℝ ↦ f x) : Summable (AddCircle.fourierCoeff f) := by
  obtain ⟨C, hC⟩ := exists_abs_pow_mul_norm_fourierCoeff_le hf
  refine ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left C).of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  have := hC n
  rw [pow_abs, abs_of_pos hn2] at this
  rw [mul_one_div, le_div_iff₀ hn2, mul_comm]
  exact this

omit hT in
/-- A twice continuously differentiable periodic complex function has summable Fourier
coefficients on a period interval. -/
theorem summable_fourierCoeffOn_of_contDiff {w : ℝ} (hw : 0 < w)
    {p : ℝ → ℂ} (hp : Function.Periodic p w) (hsmooth : ContDiff ℝ 2 p) :
    Summable (fun n : ℤ ↦ AddCircle.fourierCoeffOn hw p n) := by
  have : Fact (0 < w) := ⟨hw⟩
  have hlift : ContDiff ℝ 2 (fun t : ℝ ↦ hp.lift t) := by
    simpa only [Function.Periodic.lift_coe] using hsmooth
  refine (summable_fourierCoeff_of_contDiff hlift).congr fun n ↦ ?_
  rw [fourierCoeff_eq_fourierCoeffOn 0]
  simp only [zero_add, Function.Periodic.lift_coe]

omit hT in
/-- The Fourier series of a twice continuously differentiable periodic complex function
converges to that function at every real coordinate. -/
theorem _root_.Function.Periodic.hasSum_fourier_smul_fourierCoeffOn_of_contDiff
    {w : ℝ} {p : ℝ → ℂ} (hp : Function.Periodic p w) (hw : 0 < w)
    (hsmooth : ContDiff ℝ 2 p) (x : ℝ) :
    HasSum (fun n : ℤ ↦ AddCircle.fourier n (x : AddCircle (w - 0)) •
      AddCircle.fourierCoeffOn hw p n) (p x) := by
  have hp' : Function.Periodic p (w - 0) := by simpa only [sub_zero] using hp
  exact hp'.hasSum_fourier_smul_fourierCoeffOn hw hsmooth.continuous.continuousOn
    (summable_fourierCoeffOn_of_contDiff hw hp hsmooth).norm x

/-- **The Fourier expansion of a `C²` function with a multiplier.** Let `φ : ℝ → ℂ` be `C²` with
`φ(x + T) = e(ν) φ(x)`, where `e(t) = exp(2πit)`. Then for every real `x`,
`φ(x) = ∑_{n ∈ ℤ} c_{ν + n} e((ν + n)x/T)` with `c_μ = T⁻¹ ∫₀^T e(-μt/T) φ(t) dt`. Indeed
`t ↦ e(-νt/T) φ(t)` is a `T`-periodic `C²` function, so its Fourier series converges absolutely
(`summable_fourierCoeff_of_contDiff`). -/
theorem hasSum_integral_cexp_mul_mul_cexp_of_contDiff {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) {ν : ℝ}
    (hper : ∀ x, φ (x + T) = cexp (2 * π * I * ν) * φ x) (x : ℝ) :
    HasSum (fun n : ℤ ↦ ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
      cexp (-(2 * π * I * (ν + n) * t / T)) * φ t) * cexp (2 * π * I * (ν + n) * x / T))
      (φ x) := by
  have hT0 : 0 < T := hT.out
  set ψ : ℝ → ℂ := fun t ↦ cexp (-(2 * π * I * ν * t / T)) * φ t
  have hψper : Function.Periodic ψ T := by
    intro t
    simp only [ψ, hper]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  have hψc : ContDiff ℝ 2 ψ :=
    (((contDiff_const.mul ofRealCLM.contDiff).div_const _).neg).cexp.mul hφ
  have h := hψper.hasSum_fourier_smul_fourierCoeffOn_of_contDiff hT0 hψc x
  have hmode (n : ℤ) : AddCircle.fourierCoeffOn hT0 ψ n =
      (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (-(2 * π * I * (ν + n) * t / T)) * φ t := by
    rw [fourierCoeffOn_eq_integral_exp, Complex.real_smul, sub_zero, ofReal_inv]
    congr 1
    refine intervalIntegral.integral_congr (μ := MeasureTheory.volume) fun t _ ↦ ?_
    simp only [ψ, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hφx : φ x = cexp (2 * π * I * ν * x / T) * ψ x := by
    simp only [ψ, ← mul_assoc, ← Complex.exp_add]
    rw [show 2 * π * I * ν * x / T + -(2 * π * I * ν * x / T) = 0 by ring, Complex.exp_zero,
      one_mul]
  rw [hφx]
  convert h.mul_left (cexp (2 * π * I * ν * x / T)) using 2 with n
  rw [AddCircle.fourier_coe_apply, sub_zero, hmode, smul_eq_mul]
  -- split the twisted mode `e((ν + n)x/T)` into the multiplier part and the `n`-th mode
  rw [show 2 * π * I * (ν + n) * x / T = 2 * π * I * ν * x / T + 2 * π * I * n * x / T by ring,
    Complex.exp_add]
  ring

omit hT in
/-- The Fourier monomial `z ↦ e^{2πinz/T}`, extended to all of `ℂ`, is `T`-periodic. -/
theorem periodic_cexp_two_pi_mul_I_mul_div (n : ℤ) :
    Function.Periodic (fun z : ℂ ↦ cexp (2 * π * I * n * z / T)) T := fun z ↦ by
  rcases eq_or_ne T 0 with rfl | hT0
  · simp
  have hTc : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT0
  dsimp only
  rw [show 2 * π * I * n * (z + T) / T = 2 * π * I * n * z / T + n * (2 * π * I) by
    field_simp, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

omit hT in
/-- **Shifting a period integral off the real axis.** If `h` is `T`-periodic and holomorphic on the
closed strip `|Im z| ≤ |y|`, then its integral over a period of the real axis equals its integral
over a period of the horizontal line `Im z = y`. The integrals over the two vertical sides of the
rectangle with corners `0` and `T + y i` cancel by periodicity, so this is Cauchy's theorem for
that rectangle. -/
theorem integral_eq_integral_add_mul_I_of_differentiableOn_strip {h : ℂ → ℂ} {y : ℝ}
    (hper : ∀ z : ℂ, |z.im| ≤ |y| → h (z + T) = h z)
    (hh : DifferentiableOn ℂ h {z | |z.im| ≤ |y|}) :
    ∫ x in (0 : ℝ)..T, h x = ∫ x in (0 : ℝ)..T, h (x + y * I) := by
  have hmem {t : ℝ} (ht : t ∈ [[0, y]]) : |t| ≤ |y| := by
    simpa using Set.abs_sub_left_of_mem_uIcc ht
  have key : (∫ x in (0 : ℝ)..T, h x) - (∫ x in (0 : ℝ)..T, h (x + y * I)) +
      I • (∫ t in (0 : ℝ)..y, h (T + t * I)) - I • ∫ t in (0 : ℝ)..y, h (t * I) = 0 := by
    simpa using integral_boundary_rect_eq_zero_of_differentiableOn h 0 (T + y * I)
      (hh.mono fun z hz ↦ hmem (by simpa using hz.2))
  have hside : ∫ t in (0 : ℝ)..y, h (T + t * I) = ∫ t in (0 : ℝ)..y, h (t * I) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [add_comm]
      exact hper _ (by simpa using hmem ht)
  rw [hside, add_sub_cancel_right, sub_eq_zero] at key
  exact key

omit hT in
/-- **Translating a period integral by a complex number.** If `h` is entire and `T`-periodic, then
its integral over a period of the line `ℝ + w` equals its integral over a period of the real axis,
for every `w : ℂ`. The real part of `w` does not matter by periodicity, and the imaginary part by
`TauCeti.integral_eq_integral_add_mul_I_of_differentiableOn_strip`. -/
theorem _root_.Function.Periodic.intervalIntegral_comp_add_eq_of_differentiable {h : ℂ → ℂ}
    (hper : Function.Periodic h T) (hh : Differentiable ℂ h) (w : ℂ) :
    ∫ x in (0 : ℝ)..T, h (x + w) = ∫ x in (0 : ℝ)..T, h x := by
  have hline : Function.Periodic (fun t : ℝ ↦ h (t + w.im * I)) T := fun t ↦ by
    simpa [add_right_comm] using hper (t + w.im * I)
  have hre : ∫ x in (0 : ℝ)..T, h (x + w) = ∫ x in (0 : ℝ)..T, h (x + w.im * I) := by
    have hw (x : ℝ) : h (x + w) = h (((x + w.re : ℝ) : ℂ) + w.im * I) := by
      rw [ofReal_add, add_assoc, re_add_im]
    simp_rw [hw]
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ h (t + w.im * I)), zero_add,
      add_comm T, hline.intervalIntegral_add_eq w.re 0, zero_add]
  rw [hre, integral_eq_integral_add_mul_I_of_differentiableOn_strip (fun z _ ↦ hper z)
    hh.differentiableOn]

/-- **Exponential decay of the Fourier coefficients of a function holomorphic in a strip.** If
`f : AddCircle T → ℂ` is the restriction to `ℝ` of a function `g` which is `T`-periodic and
holomorphic on the closed strip `|Im z| ≤ δ`, and bounded there by `M`, then
`‖fourierCoeff f n‖ ≤ M e^{-2π |n| δ / T}`. -/
theorem norm_fourierCoeff_le_of_differentiableOn_strip {f : AddCircle T → ℂ} {g : ℂ → ℂ}
    {δ M : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x : ℝ, f x = g x)
    (hper : ∀ z : ℂ, |z.im| ≤ δ → g (z + T) = g z)
    (hg : DifferentiableOn ℂ g {z | |z.im| ≤ δ}) (hM : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M)
    (n : ℤ) : ‖AddCircle.fourierCoeff f n‖ ≤ M * Real.exp (-(2 * π * |(n : ℝ)| * δ / T)) := by
  have hT0 : 0 < T := hT.out
  -- The contour of the coefficient integral is shifted to the horizontal line `Im z = y`, on the
  -- side of the real axis where the Fourier monomial `e^{-2πinz/T}` is small.
  obtain ⟨y, hyδ, hny⟩ : ∃ y : ℝ, |y| = δ ∧ (n : ℝ) * y = -(|(n : ℝ)| * δ) := by
    rcases le_or_gt 0 (n : ℝ) with hn | hn
    · exact ⟨-δ, by simp [abs_of_nonneg hδ], by rw [abs_of_nonneg hn]; ring⟩
    · exact ⟨δ, abs_of_nonneg hδ, by rw [abs_of_neg hn]; ring⟩
  set h : ℂ → ℂ := fun z ↦ cexp (2 * π * I * (-n : ℤ) * z / T) * g z with hh
  have hshift : ∫ x in (0 : ℝ)..T, h x = ∫ x in (0 : ℝ)..T, h (x + y * I) := by
    refine integral_eq_integral_add_mul_I_of_differentiableOn_strip (fun z hz ↦ ?_)
      ((differentiable_exp.comp (by fun_prop)).differentiableOn.mul (hyδ ▸ hg))
    simp only [hh, periodic_cexp_two_pi_mul_I_mul_div (-n) z, hper z (hyδ ▸ hz)]
  -- On the shifted line, `|e^{-2πinz/T}| = e^{2πny/T} = e^{-2π|n|δ/T}`.
  have hbound (x : ℝ) : ‖h (x + y * I)‖ ≤ M * Real.exp (-(2 * π * |(n : ℝ)| * δ / T)) := by
    have hre : (2 * π * I * (-n : ℤ) * (x + y * I) / T).re = -(2 * π * |(n : ℝ)| * δ / T) := by
      rw [show 2 * π * I * (-n : ℤ) * (x + y * I) / T =
          ((2 * π * (n * y) / T : ℝ) : ℂ) + ((-(2 * π * n * x / T) : ℝ) : ℂ) * I by
        push_cast; linear_combination (-(2 * π * n * y / T : ℂ)) * I_sq, hny]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      ring
    rw [hh, norm_mul, norm_exp, hre, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (by simp [hyδ])) (Real.exp_pos _).le
  -- The coefficient is `T⁻¹ ∫₀ᵀ h`, which is now bounded by the shifted integral.
  rw [fourierCoeff_eq_fourierCoeffOn 0, AddCircle.fourierCoeffOn_eq_integral]
  have hint : ∫ x in (0 : ℝ)..0 + T, AddCircle.fourier (-n) (x : AddCircle (0 + T - 0)) • f x =
      ∫ x in (0 : ℝ)..T, h x := by
    rw [zero_add]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [AddCircle.fourier_coe_apply, hfg, smul_eq_mul, hh]
    congr 2
    push_cast
    ring
  rw [hint, hshift, norm_smul]
  calc _ ≤ ‖1 / (0 + T - 0)‖ * (M * Real.exp (-(2 * π * |(n : ℝ)| * δ / T)) * |T - 0|) := by
        gcongr
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ hbound x
    _ = M * Real.exp (-(2 * π * |(n : ℝ)| * δ / T)) := by
        simp [abs_of_pos hT0]
        field_simp

end Circle

section UnitCircle

open AddCircle
open scoped Real

local instance decayTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **`C²` data on the unit circle have summable Fourier coefficients.** If `θ ↦ φ(e^{iθ})` is of
class `C²`, its Fourier coefficients on `[0, 2π]` are summable. -/
theorem summable_fourierCoeffOn_circleMap_of_contDiff {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ 2 fun θ ↦ φ (circleMap 0 1 θ)) :
    Summable fun n : ℤ ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ φ (circleMap 0 1 θ)) n
        := by
  convert summable_fourierCoeff_of_contDiff (f := fun x : AddCircle (2 * π) ↦ φ (toCircle x))
    (by simpa [coe_toCircle_coe_eq_circleMap] using hφ) using 1
  exact (funext (fourierCoeff_comp_toCircle φ)).symm

end UnitCircle

end TauCeti
