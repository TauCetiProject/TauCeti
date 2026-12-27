/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.SquareFunction
import TauCeti.Analysis.Distribution.SchwartzSpace.MaximalFunction
import TauCeti.Analysis.Fourier.LittlewoodPaley.MeanZero

/-!
# The `L²` bound of a dyadic paraproduct

Let `V` be a real inner product space of finite dimension `n`, let `Φ` and `θ` be Schwartz functions
on `V` with `∫ θ = 0`, and let `Φ_j x = |(2 ^ j) ^ n| Φ (2 ^ j x)` and
`θ_j x = |(2 ^ j) ^ n| θ (2 ^ j x)`, `j ∈ ℤ`. The **paraproduct** with coefficients `b j` is the
bilinear form

`P f g = ∑ j, ∫ b j x (Φ_j ⋆ f) x (θ_j ⋆ g) x dx`.

If the `b j` satisfy the Carleson condition `∑ (2 ^ (-j) ≤ r), ∫_(ball x₀ r) |b j| ^ 2 ≤ A² r ^ n`
for all balls, the sum converges for all Schwartz functions `f` and `g`, and
`|P f g| ≤ C A ‖f‖₂ ‖g‖₂` with `C` depending only on `V`, `Φ` and `θ`.

This is `SchwartzMap.exists_linearMap_hasSum_paraproduct_and_norm_le`. It follows from
`TauCeti.exists_linearMap_hasSum_integral_mul_convolution_and_norm_le`, the same for two families of
Schwartz kernels with a square function bound for each of the two factors.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module
open scoped Convolution ENNReal NNReal SchwartzMap

namespace SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Carleson embedding theorem for the dyadic dilates `Φ_j x = |(2 ^ j) ^ n| Φ (2 ^ j x)` and
the weights `|b j| ^ 2`, with the Carleson condition in terms of the power `r ^ n` of the radius. -/
private theorem exists_tsum_lintegral_mul_eNorm_convolution_sq_le (Φ : 𝓢(V, ℂ)) :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j)) →
      (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤ A ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) →
      ∀ f : 𝓢(V, ℂ), ∑' j : ℤ, ∫⁻ x, ‖b j x‖ₑ ^ 2 * ‖convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x‖ₑ ^ 2 ≤
          C * A ^ 2 * eLpNorm f 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := exists_tsum_lintegral_mul_eNorm_convolution_dilate_rpow_le
    (ι := ℤ) (F := ℂ) volume Φ one_lt_two
  have hv0 : volume (ball (0 : V) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  refine ⟨C * (volume (ball (0 : V) 1))⁻¹.toNNReal, fun {b A} hb hA f ↦ ?_⟩
  have h := hC (c := fun j : ℤ ↦ (2 : ℝ) ^ j) (fun j ↦ zpow_ne_zero j two_ne_zero)
    (a := fun j x ↦ ‖b j x‖ₑ ^ 2) (A := (A : ℝ≥0∞) ^ 2 * (volume (ball (0 : V) 1))⁻¹)
    (fun j ↦ (hb j).eNorm.pow_const 2) (fun x r s hs ↦ ?_)
    f.continuous.aestronglyMeasurable.eNorm
  · simp only [ENNReal.rpow_two, ← convolution_apply] at h
    rw [← TauCeti.eLpNorm_two_sq_eq_lintegral f.continuous.aestronglyMeasurable] at h
    refine h.trans_eq ?_
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hv0)]
    ring
  · simp only [abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) _), ← zpow_neg] at hs
    obtain rfl | ⟨j, hj⟩ := s.eq_empty_or_nonempty
    · simp
    -- `r ^ n` is the quotient of the volumes of the balls of radius `r` and `1`.
    have hr : 0 < r := (zpow_pos two_pos _).trans (hs j hj)
    refine (hA x r hr s fun j hj ↦ (hs j hj).le).trans_eq ?_
    rw [Measure.addHaar_ball_of_pos volume x hr, mul_assoc, mul_left_comm _ (ENNReal.ofReal _),
      ENNReal.inv_mul_cancel hv0 measure_ball_lt_top.ne, mul_one]

/-- **The `L²` bound of a dyadic paraproduct.** Let `Φ` and `θ` be Schwartz functions with
`∫ θ = 0` on a real inner product space `V` of finite dimension `n`. There is a constant `C` with
the following property. Let the almost everywhere strongly measurable functions `b j`, `j ∈ ℤ`,
satisfy the Carleson condition
`∑ j ∈ s, ∫_(ball x₀ r) |b j| ^ 2 ≤ A² r ^ n` for every ball of radius `r > 0` and every finite set
`s` of integers `j` with `2 ^ (-j) ≤ r`. Then there is a bilinear form `P` on the Schwartz functions
such that `∑ j, ∫ b j (Φ_j ⋆ f) (θ_j ⋆ g)` converges to `P f g` and `|P f g| ≤ C A ‖f‖₂ ‖g‖₂`, where
`Φ_j x = |(2 ^ j) ^ n| Φ (2 ^ j x)` and `θ_j x = |(2 ^ j) ^ n| θ (2 ^ j x)`. -/
theorem exists_linearMap_hasSum_paraproduct_and_norm_le (Φ : 𝓢(V, ℂ)) {θ : 𝓢(V, ℂ)}
    (hθ : ∫ x, θ x = 0) :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j)) →
      (∀ (x₀ : V) (r : ℝ), 0 < r → ∀ s : Finset ℤ, (∀ j ∈ s, (2 : ℝ) ^ (-j) ≤ r) →
        ∑ j ∈ s, ∫⁻ x in ball x₀ r, ‖b j x‖ₑ ^ 2 ≤ A ^ 2 * ENNReal.ofReal (r ^ finrank ℝ V)) →
      ∃ P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ,
        (∀ f g, HasSum (fun j : ℤ ↦ ∫ x, b j x *
          convolution (lsmul ℂ ℂ)
            (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) f x *
          convolution (lsmul ℂ ℂ)
            (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) g x)
          (P f g)) ∧
        ∀ f g, ‖P f g‖ ≤ C * A * (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  obtain ⟨C₁, hC₁⟩ := exists_tsum_lintegral_mul_eNorm_convolution_sq_le Φ
  obtain ⟨C₂, hC₂⟩ := θ.exists_tsum_eLpNorm_convolution_dilate_two_zpow_mul_sq_le (F := ℂ) hθ
  refine ⟨NNReal.sqrt (C₁ * C₂), fun {b A} hb hbA ↦ ?_⟩
  have hconv (k g : 𝓢(V, ℂ)) :
      ⇑(convolution (lsmul ℂ ℂ) k g) = (k ⋆[lsmul ℂ ℂ, volume] g : V → ℂ) :=
    funext (convolution_apply _ k g)
  obtain ⟨P, hP, hPle⟩ := TauCeti.exists_linearMap_hasSum_integral_mul_convolution_and_norm_le
    (k := fun j : ℤ ↦ |((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero))
    (l := fun j : ℤ ↦ |((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero))
    (B := C₁ * A ^ 2) (D := C₂) hb
    (fun f ↦ by simpa only [ENNReal.coe_mul, ENNReal.coe_pow] using hC₁ hb hbA f)
    (fun g ↦ by simpa only [hconv, mul_one] using hC₂ one_ne_zero (g.memLp 2 two_ne_zero))
  refine ⟨P, hP, fun f g ↦ ?_⟩
  have h := hPle f g
  rwa [mul_right_comm C₁, NNReal.sqrt_mul, NNReal.sqrt_sq, NNReal.coe_mul] at h

end SchwartzMap
