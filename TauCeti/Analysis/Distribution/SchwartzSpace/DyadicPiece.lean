/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Pointwise and `L¹` estimates for dyadic pieces of Fourier multipliers

Let `E` be a real inner product space of finite dimension `d` and `k` a Schwartz multiplier. The
kernel `SchwartzMap.dyadicPiece s k n` is the inverse Fourier transform of `2^(-ns) k(2^n ξ)`,
that is, `2^(-n(d + s)) (𝓕⁻ k)(2^(-n) x)`. It therefore has size `2^(-n(d + s))` and decays to any
order beyond the scale `2^n`, uniformly in `n`. Convolution with a fixed Schwartz function `f`
preserves this estimate, and for `s > -d` the products of the multipliers with `𝓕 f` have summable
`L¹` norms.

These estimates reconstruct the action of a low-frequency multiplier on Schwartz functions from
its dyadic pieces. The multiplier `k` is arbitrary, and in particular need not be supported in an
annulus.

## Main declarations

* `SchwartzMap.norm_dyadicPiece_apply`: the norm of the kernel is an amplitude times a dilate.
* `SchwartzMap.exists_norm_dyadicPiece_apply_le`: the uniform decay of the kernels.
* `SchwartzMap.exists_norm_fourierInv_dyadicPiece_smul_le`: the uniform decay of their
  convolutions with a Schwartz function.
* `SchwartzMap.summable_integral_norm_fourier_dyadicPiece_smul`: summability on the Fourier side.
-/

public section

open FourierTransform MeasureTheory Module
open scoped SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The amplitude `t ^ (-s)` and the Jacobian `(t ^ d)⁻¹` of a dilation combine to
`t ^ (-(d + s))`. -/
private theorem rpow_neg_mul_inv_pow {t : ℝ} (ht : 0 < t) (s : ℝ) (d : ℕ) :
    t ^ (-s) * (t ^ d)⁻¹ = t ^ (-(d + s)) := by
  rw [← div_eq_mul_inv, ← Real.rpow_sub_natCast ht.ne', neg_add_rev, sub_eq_add_neg]

/-- The kernel of the `n`-th dyadic piece is an amplitude times a dilate of one Schwartz
function. -/
theorem norm_dyadicPiece_apply (s : ℝ) (k : 𝓢(E, F)) (n : ℕ) (y : E) :
    ‖dyadicPiece s k n y‖ =
      (((2 : ℝ) ^ n)⁻¹) ^ (finrank ℝ E + s) * ‖𝓕⁻ k (((2 : ℝ) ^ n)⁻¹ • y)‖ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  -- The inverse transform of the dilated multiplier is a dilate with the inverse Jacobian.
  simp only [dyadicPiece_def, smul_apply, fourierInv_coe, coe_dilate, TauCeti.fourierInv_comp_smul]
  simp only [norm_smul, norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg h2.le _),
    Real.norm_eq_abs, abs_of_pos (pow_pos h2 _)]
  rw [← mul_assoc, rpow_neg_mul_inv_pow h2, Real.rpow_neg h2.le, ← Real.inv_rpow h2.le]

/-- The kernel of the `n`-th dyadic piece has size `2^(-n(d + s))` and decays to any order beyond
the scale `2^n`, uniformly in `n` and, up to a polynomial factor, under translation. -/
theorem exists_norm_dyadicPiece_apply_le (s : ℝ) (k : 𝓢(E, F)) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (x y : E),
      ‖dyadicPiece s k n y‖ ≤ A * ((((2 : ℝ) ^ n)⁻¹) ^ (finrank ℝ E + s) *
        (1 + ((2 : ℝ) ^ n)⁻¹ * ‖x‖) ^ (-(m : ℝ))) * (1 + ‖x - y‖) ^ m := by
  obtain ⟨A, hA₀, hA⟩ := (𝓕⁻ k).exists_norm_le_mul_one_add_norm_pow_inv (E' := E) m
  refine ⟨A, hA₀, fun n x y ↦ ?_⟩
  set ε : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hy : 1 + ‖ε • x‖ ≤ (1 + ‖x - y‖) * (1 + ‖ε • y‖) := by
    calc 1 + ‖ε • x‖ = 1 + ‖ε • (x - y) + ε • y‖ := by rw [← smul_add, sub_add_cancel]
      _ ≤ (1 + ‖ε • (x - y)‖) * (1 + ‖ε • y‖) := TauCeti.one_add_norm_add_le _ _
      _ ≤ _ := by
        gcongr
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hε1
  have hx : ((1 + ‖ε • x‖) ^ m)⁻¹ = (1 + ε * ‖x‖) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, norm_smul, Real.norm_of_nonneg hε.le]
  have hk := hA _ _ _ hy
  rw [hx] at hk
  rw [norm_dyadicPiece_apply]
  calc _ ≤ ε ^ (finrank ℝ E + s) *
        (A * (1 + ‖x - y‖) ^ m * (1 + ε * ‖x‖) ^ (-(m : ℝ))) := by gcongr
    _ = _ := by ring

/-- Applying the `n`-th dyadic piece of a multiplier to a Schwartz function gives a function of size
`2^(-n(d + s))` that decays to any order beyond the scale `2^n`, uniformly in `n`. -/
theorem exists_norm_fourierInv_dyadicPiece_smul_le (s : ℝ) (k : 𝓢(E, ℂ))
    (f : 𝓢(E, F)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E),
      ‖𝓕⁻ (fun ξ ↦ 𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ) x‖ ≤
        C * ((((2 : ℝ) ^ n)⁻¹) ^ (finrank ℝ E + s) *
          (1 + ((2 : ℝ) ^ n)⁻¹ * ‖x‖) ^ (-(m : ℝ))) := by
  by_cases hF : CompleteSpace F
  swap
  · exact ⟨0, le_rfl, fun n x ↦ by simp [Real.fourierInv_eq, integral_of_not_completeSpace hF]⟩
  obtain ⟨A, hA₀, hA⟩ := exists_norm_dyadicPiece_apply_le s k m
  have hw : Integrable fun z ↦ (1 + ‖z‖) ^ m * ‖f z‖ := by
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ by positivity)).2 ?_⟩
    exact (f.lintegral_one_add_norm_pow_mul_norm_le (𝕜 := ℝ) m).trans_lt ENNReal.ofReal_lt_top
  refine ⟨A * ∫ z, (1 + ‖z‖) ^ m * ‖f z‖, by positivity, fun n x ↦ ?_⟩
  set D : ℝ := (((2 : ℝ) ^ n)⁻¹) ^ (finrank ℝ E + s) * (1 + ((2 : ℝ) ^ n)⁻¹ * ‖x‖) ^ (-(m : ℝ))
  -- The inverse transform of the product is the convolution of `f` with the kernel of the piece.
  have hconv := Real.convolution_fourierInv_eq (.lsmul ℂ ℂ)
    (dyadicPiece s k n).integrable (𝓕 f : 𝓢(E, F)).integrable x
  simp only [ContinuousLinearMap.lsmul_apply] at hconv
  rw [← hconv, ← fourierInv_coe, fourierInv_fourier_eq, convolution_def]
  calc _ ≤ ∫ y, A * D * ((1 + ‖x - y‖) ^ m * ‖f (x - y)‖) := by
        refine norm_integral_le_of_norm_le ((hw.comp_sub_left x).const_mul _)
          (.of_forall fun y ↦ ?_)
        rw [ContinuousLinearMap.lsmul_apply, norm_smul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hA n x y) (norm_nonneg _)
    _ = _ := by
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun z ↦ (1 + ‖z‖) ^ m * ‖f z‖) volume x]
        ring

/-- For `s > -d`, the products of `𝓕 f` with the dyadic pieces `2^(-ns) k(2^n ξ)` of a multiplier
are integrable, with summable `L¹` norms. -/
theorem summable_integral_norm_fourier_dyadicPiece_smul (k : 𝓢(E, ℂ)) (f : 𝓢(E, F))
    {s : ℝ} (hs : -(finrank ℝ E : ℝ) < s) :
    (∀ n, Integrable fun ξ ↦ 𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ) ∧
      Summable fun n ↦ ∫ ξ, ‖𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ‖ := by
  have hi (n : ℕ) : Integrable fun ξ ↦ 𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ := by
    simp only [← fourier_coe]
    exact (𝓕 (dyadicPiece s k n) : 𝓢(E, ℂ)).integrable.smul_bdd
      (SchwartzMap.seminorm ℝ 0 0 (𝓕 f)) (𝓕 f).continuous.aestronglyMeasurable
      (.of_forall fun ξ ↦ (𝓕 f).norm_le_seminorm ℝ ξ)
  refine ⟨hi, ?_⟩
  have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ) ^ (-(finrank ℝ E + s))) ^ n :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (hgeom.mul_right ((∫ ξ, ‖k ξ‖) * SchwartzMap.seminorm ℝ 0 0 (𝓕 f)))
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hk : Integrable fun ξ ↦ ‖k ((2 : ℝ) ^ n • ξ)‖ := (k.integrable.comp_smul h2.ne').norm
  calc ∫ ξ, ‖𝓕 (dyadicPiece s k n : E → ℂ) ξ • 𝓕 f ξ‖
      ≤ ∫ ξ, ((2 : ℝ) ^ n) ^ (-s) * SchwartzMap.seminorm ℝ 0 0 (𝓕 f) *
          ‖k ((2 : ℝ) ^ n • ξ)‖ := by
        refine integral_mono (hi n).norm (hk.const_mul _) fun ξ ↦ ?_
        simp only [fourier_dyadicPiece, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg h2.le (-s))]
        rw [mul_right_comm]
        gcongr
        exact (𝓕 f).norm_le_seminorm ℝ ξ
    _ = _ := by
        rw [integral_const_mul, Measure.integral_comp_smul volume (fun ξ ↦ ‖k ξ‖),
          Real.rpow_pow_comm zero_le_two, ← rpow_neg_mul_inv_pow h2, abs_of_pos (by positivity),
          smul_eq_mul]
        ring

end SchwartzMap
