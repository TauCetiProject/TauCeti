/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Sum
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous

/-!
# The `L²` square function of a Schwartz kernel of mean zero

Let `ψ` be a Schwartz function on a real inner product space `E` of finite dimension `n`, with
`∫ ψ = 0`, and let `ψ_t x = t ^ (-n) ψ (t⁻¹ x)`, `t > 0`. Then there is a constant `C` with

`∫_0^∞ ‖ψ_t ⋆ f‖₂² dt / t ≤ C ‖f‖₂²` for all `f ∈ L²` with values in a complex Hilbert space.

This bound is the Plancherel step in the proof (Fefferman–Stein) that for `b ∈ BMO` the measure
`|ψ_t * b(y)|² dy dt/t` is a Carleson measure: it is applied to the part of `b` near a ball.

It follows from its dyadic form, a bound of `∑ j, ‖ψ_{2 ^ (-j) t} ⋆ f‖₂²` over `j ∈ ℤ` with a
constant independent of `t`. By Plancherel's theorem that is a uniform bound of the sums
`∑ j, ‖𝓕 ψ (2 ^ j ξ)‖ ^ 2`, and replacing `t` by another scale only replaces `ξ` by a multiple.

* `SchwartzMap.exists_tsum_eLpNorm_convolution_dilate_two_zpow_mul_sq_le`: the dyadic form.
* `SchwartzMap.exists_eLpNorm_eLpNorm_convolution_dilate_two_zpow_mul_le`: the dyadic form as a
  bound of the `ℓ²(L²)` norm of the family of convolutions, which is combined with almost
  orthogonality of the scales in
  `TauCeti/MeasureTheory/Integral/CalderonZygmund/T1/Truncation.lean`.
* `SchwartzMap.exists_lintegral_eLpNorm_convolution_pow_inv_smul_comp_inv_smul_sq_le`: the bound
  over all scales `t > 0`.

## References

* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. I, §6.3 and Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Module
open scoped Convolution ENNReal FourierTransform NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace SchwartzMap

/-- **The dyadic `L²` square function bound for a Schwartz kernel of mean zero.** If `∫ ψ = 0`,
there is a constant `C` such that for every `r ≠ 0` the dilates
`ψ_j x = |(2 ^ j r) ^ dim E| ψ (2 ^ j r x)`, `j ∈ ℤ`, satisfy `∑ j, ‖ψ_j ⋆ f‖₂² ≤ C ‖f‖₂²` for
every `f ∈ L²` with values in a complex Hilbert space. The constant does not depend on `r`. -/
theorem exists_tsum_eLpNorm_convolution_dilate_two_zpow_mul_sq_le (ψ : 𝓢(E, ℂ))
    (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {r : ℝ} (hr : r ≠ 0) {f : E → F}, MemLp f 2 → ∑' j : ℤ, eLpNorm
      ((|((2 : ℝ) ^ j * r) ^ finrank ℝ E| •
          ψ.dilate (mul_ne_zero (zpow_ne_zero j two_ne_zero) hr) : 𝓢(E, ℂ))
        ⋆[lsmul ℂ ℂ, volume] f) 2 volume ^ 2 ≤ C * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := (𝓕 ψ).exists_forall_sum_norm_two_zpow_smul_sq_le
    (by rw [fourier_coe, Real.fourier_apply_zero, hψ])
  refine ⟨C.toNNReal, fun {r} hr {f} hf ↦ ?_⟩
  rw [ENNReal.ofNNReal_toNNReal]
  refine TauCeti.tsum_eLpNorm_convolution_sq_le (fun j ↦ SchwartzMap.integrable _)
    (fun ξ s ↦ ?_) hf
  -- The Fourier transform of `ψ_j` is `ξ ↦ 𝓕 ψ (2 ^ (-j) r⁻¹ ξ)`.
  have hk (j : ℤ) : 𝓕 (|((2 : ℝ) ^ j * r) ^ finrank ℝ E| •
      ψ.dilate (mul_ne_zero (zpow_ne_zero j two_ne_zero) hr)) ξ =
        𝓕 ψ ((2 : ℝ) ^ (-j) • r⁻¹ • ξ) := by
    rw [FourierTransform.fourier_smul, smul_apply, fourier_dilate_apply, smul_inv_smul₀
      (abs_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (zpow_ne_zero j two_ne_zero) hr))), mul_inv,
      zpow_neg, mul_smul]
  simp only [← fourier_coe, hk]
  simpa using hC (r⁻¹ • ξ) (s.map (Equiv.neg ℤ).toEmbedding)

/-- If `∫ ψ = 0`, there is a constant `C` such that for every `r ≠ 0` the `ℓ²(L²)` norm of the
family `ψ_j ⋆ f`, `j ∈ ℤ`, with `ψ_j x = |(2 ^ j r) ^ dim E| ψ (2 ^ j r x)`, is at most `C ‖f‖₂`,
for every `f ∈ L²` with values in a complex Hilbert space. The constant does not depend on `r`. -/
theorem exists_eLpNorm_eLpNorm_convolution_dilate_two_zpow_mul_le (ψ : 𝓢(E, ℂ))
    (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {r : ℝ} (hr : r ≠ 0) {f : E → F}, MemLp f 2 → eLpNorm (fun j : ℤ ↦ eLpNorm
      ((|((2 : ℝ) ^ j * r) ^ finrank ℝ E| •
          ψ.dilate (mul_ne_zero (zpow_ne_zero j two_ne_zero) hr) : 𝓢(E, ℂ))
        ⋆[lsmul ℂ ℂ, volume] f) 2 volume) 2 Measure.count ≤ C * eLpNorm f 2 volume := by
  obtain ⟨C, hC⟩ := ψ.exists_tsum_eLpNorm_convolution_dilate_two_zpow_mul_sq_le (F := F) hψ
  refine ⟨NNReal.sqrt C, fun {r} hr {f} hf ↦ (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_⟩
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  refine le_of_eq_of_le ?_ (hC hr hf)
  simp

/-- **The `L²` square function bound for a Schwartz kernel of mean zero.** If `∫ ψ = 0`, there is a
constant `C` such that the dilates `ψ_t x = t ^ (-dim E) ψ (t⁻¹ x)`, `t > 0`, satisfy
`∫_0^∞ ‖ψ_t ⋆ f‖₂² dt / t ≤ C ‖f‖₂²` for every `f ∈ L²` with values in a complex Hilbert space.
The measure `dt / t` on `(0, ∞)` is `TauCeti.multHaar`. -/
theorem exists_lintegral_eLpNorm_convolution_pow_inv_smul_comp_inv_smul_sq_le (ψ : 𝓢(E, ℂ))
    (hψ : ∫ x, ψ x = 0) :
    ∃ C : ℝ≥0, ∀ {f : E → F}, MemLp f 2 → ∫⁻ t, eLpNorm
      ((fun x ↦ (t ^ finrank ℝ E)⁻¹ • ψ (t⁻¹ • x)) ⋆[lsmul ℂ ℂ, volume] f) 2 volume ^ 2
        ∂TauCeti.multHaar ≤ C * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := ψ.exists_tsum_eLpNorm_convolution_dilate_two_zpow_mul_sq_le (F := F) hψ
  refine ⟨C * (Real.log 2).toNNReal, fun {f} hf ↦ ?_⟩
  rw [ENNReal.coe_mul, mul_right_comm]
  refine TauCeti.lintegral_multHaar_le_of_forall_tsum_zpow_mul_le one_lt_two fun s hs ↦ ?_
  have hs0 : 0 < s := one_pos.trans_le hs.1
  refine Eq.trans_le ?_ (hC (inv_ne_zero hs0.ne') hf)
  -- With `t = 2 ^ (-j) s`, the kernel `ψ_t` is the `j`-th dyadic dilate for `r = s⁻¹`.
  refine ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun j ↦ ?_)
  have hinv : ((2 : ℝ) ^ (-j) * s)⁻¹ = 2 ^ j * s⁻¹ := by rw [mul_inv, zpow_neg, inv_inv]
  have hpos : (0 : ℝ) ≤ (2 ^ j * s⁻¹) ^ finrank ℝ E := by positivity
  simp only [Equiv.neg_apply, ← inv_pow, hinv]
  congr 3
  ext x
  rw [smul_apply, dilate_apply, abs_of_nonneg hpos]

end SchwartzMap
