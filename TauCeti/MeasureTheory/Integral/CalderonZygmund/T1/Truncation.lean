/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
import TauCeti.Analysis.Fourier.LittlewoodPaley.MeanZero
import TauCeti.Analysis.Normed.Group.BilinearSum
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.AlmostOrthogonality
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Bump

/-!
# The truncated `T(1)` theorem

Let `B` be a separately continuous bilinear form on Schwartz functions that satisfies the hypotheses
of the `T(1)` theorem, with `T1 = T*1 = 0` (`TauCeti.HasPairingOneBMO` with constant `0`). Let `θ`
and `θ'` be normalized bumps of integral zero and write `g_j x = 2 ^ (j n) g (2 ^ j x)`, `n` the
dimension. This file bounds `B` on finite sums over the scales, for any families `F` and `G` of
Schwartz functions (`TauCeti.exists_eNorm_apply_sum_sum_convolution_le`):

`‖B (∑ j ∈ s, θ_j ⋆ F j) (∑ k ∈ t, θ'_k ⋆ G k)‖ ≤ D (C_K + C_W) (∑ ‖F j‖₂²)^½ (∑ ‖G k‖₂²)^½`.

For `F j = ψ_j ⋆ f` and `G k = ψ'_k ⋆ g` with `∫ ψ = ∫ ψ' = 0`, the square function bound gives
(`TauCeti.exists_norm_apply_sum_sum_convolution_le`)

`‖B (∑ j ∈ s, θ_j ⋆ (ψ_j ⋆ f)) (∑ k ∈ t, θ'_k ⋆ (ψ'_k ⋆ g))‖ ≤ D (C_K + C_W) ‖f‖₂ ‖g‖₂`.

The constants `D` do not depend on the finite sets `s` and `t` of scales. In the proof of the
`T(1)` theorem the reproducing formula writes a difference of two averages of a function as such a
sum, so that the bound passes to the limit over all scales.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module SchwartzMap
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Almost orthogonality for finite sums over the scales.** Let `V` be a real inner product space
of dimension `n`. There is `D`, depending on `V`, `δ` and `N`, with the following property. Let the
bilinear form `B` be continuous in each variable, have the off-diagonal kernel `K`, a standard
kernel with constant `C_K` and exponent `δ`, and be weakly bounded of order `N` with constant `C_W`.
Suppose that `T1 = 0` and `T*1 = 0`, that is `TauCeti.HasPairingOneBMO` with the constant `0`. Let
`θ` and `θ'` be normalized bumps of order `max N 1` at `0` of scale `1`, with `∫ θ = ∫ θ' = 0`.
Then, with `θ_j x = |(2 ^ j) ^ n| θ (2 ^ j x)`, the value of `B` at `∑ j ∈ s, θ_j ⋆ F j` and
`∑ k ∈ t, θ'_k ⋆ G k` is at most `D (C_K + C_W)` times the `ℓ²(L²)` norms of `F` and `G`, for all
families `F` and `G` of Schwartz functions and all finite `s` and `t`. -/
theorem exists_eNorm_apply_sum_sum_convolution_le (δ : ℝ) (N : ℕ) :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {θ θ' : 𝓢(V, ℂ)}, (∀ g, Continuous fun f ↦ B f g) → (∀ f, Continuous (B f)) →
      HasOffDiagKernel B K volume → IsStandardKernel K (finrank ℝ V) C_K δ →
      HasWeakBoundedness B N C_W →
      HasPairingOneBMO B K volume 0 → HasPairingOneBMO B.flip (fun u v ↦ K v u) volume 0 →
      IsNormalizedBump θ (max N 1) 0 1 → IsNormalizedBump θ' (max N 1) 0 1 → ∫ x, θ x = 0 →
      ∫ x, θ' x = 0 → ∀ (s t : Finset ℤ) (F G : ℤ → 𝓢(V, ℂ)),
      ‖B (∑ j ∈ s, convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero)) (F j))
        (∑ k ∈ t, convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ k) ^ finrank ℝ V| • θ'.dilate (zpow_ne_zero k two_ne_zero)) (G k))‖ₑ ≤
        ENNReal.ofReal (D * (C_K + C_W)) *
          eLpNorm (fun j ↦ eLpNorm (F j) 2 volume) 2 Measure.count *
          eLpNorm (fun k ↦ eLpNorm (G k) 2 volume) 2 Measure.count := by
  obtain ⟨D, hD, hsum⟩ :=
    exists_tsum_tsum_lintegral_lintegral_mul_norm_apply_mul_le δ (volume : Measure V) N
  refine ⟨D.toNNReal, fun {B K C_K C_W θ θ'} hc₁ hc₂ hB hK hW hT hT' hθ hθ' hθ0 hθ0' s t F G ↦ ?_⟩
  set n := finrank ℝ V
  have h2 (j : ℤ) : (0 : ℝ) < 2 ^ j := by positivity
  -- The bumps `τ φ j x` of scale `2 ^ (-j)` at `x` made of `φ`, and the cutoffs `η j x`.
  set τ : 𝓢(V, ℂ) → ℤ → V → 𝓢(V, ℂ) := fun φ j x ↦ (φ.dilate (h2 j).ne').compSubConstCLM ℂ x
  have hτ {φ : 𝓢(V, ℂ)} (hφ : IsNormalizedBump φ (max N 1) 0 1) (j : ℤ) (x : V) :
      IsNormalizedBump (τ φ j x) (max N 1) x (2 ^ (-j)) := by
    have h := hφ.compSubConstCLM_dilate (h2 j).ne' x
    rw [abs_of_pos (h2 j)] at h
    simpa [zpow_neg] using h
  have hτ0 {φ : 𝓢(V, ℂ)} (hφ : ∫ x, φ x = 0) (j : ℤ) (x : V) : ∫ u, τ φ j x u = 0 := by
    simp only [τ, compSubConstCLM_apply, dilate_apply]
    rw [integral_sub_right_eq_self (fun u ↦ φ ((2 : ℝ) ^ j • u)) x, Measure.integral_comp_smul,
      hφ, smul_zero]
  let b : ContDiffBump (0 : V) := ⟨2, 3, two_pos, by norm_num⟩
  set η : ℤ → V → 𝓢(V, ℂ) := fun j x ↦ b.cutoffAt x (h2 (-j)).ne'
  have hηc (j : ℤ) (x : V) : HasCompactSupport (η j x) := b.hasCompactSupport_cutoffAt x _
  have hη (j : ℤ) (x : V) : ∀ u ∈ ball x (2 * 2 ^ (-j)), η j x u = 1 := fun u hu ↦
    b.cutoffAt_eq_one_of_mem_closedBall (h2 (-j))
      (by rw [mul_comm]; exact ball_subset_closedBall hu)
  have hτs (φ : 𝓢(V, ℂ)) (j : ℤ) (x : V) : (|((2 : ℝ) ^ j) ^ n| •
      φ.dilate (zpow_ne_zero j two_ne_zero) : 𝓢(V, ℂ)).compSubConstCLM ℂ x =
        ((2 : ℝ) ^ j) ^ n • τ φ j x := by
    rw [abs_of_nonneg (by positivity)]
    ext u; simp [τ]
  have hval (j k : ℤ) (x y : V) :
      ‖B (((2 : ℝ) ^ j) ^ n • τ θ j x) (((2 : ℝ) ^ k) ^ n • τ θ' k y)‖ₑ =
        ENNReal.ofReal ((2 ^ j) ^ n * (2 ^ k) ^ n * ‖B (τ θ j x) (τ θ' k y)‖) := by
    rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_smul,
      mul_comm (((2 : ℝ) ^ k) ^ n)]
    rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
  have key (j k : ℤ) := eNorm_apply_convolution_convolution_le hc₁ hc₂
    (|((2 : ℝ) ^ j) ^ n| • θ.dilate (zpow_ne_zero j two_ne_zero)) (F j)
    (|((2 : ℝ) ^ k) ^ n| • θ'.dilate (zpow_ne_zero k two_ne_zero)) (G k)
  simp only [hτs, hval] at key
  have hle := (B.eNorm_apply_sum_sum_le_tsum_tsum (s := s) (t := t) fun j _ k _ ↦ key j k).trans <|
    hsum (p := 2) (q := 2) hB hK hW (hτ hθ) (hτ hθ') (hτ0 hθ0) (hτ0 hθ0') hηc hη
      (fun j x ↦ hasPairingOneBMO_zero_iff.1 hT (hηc j x) (hη j x) (hτ hθ' j x).tsupport_subset
        (hτ0 hθ0' j x))
      (fun j x ↦ hasPairingOneBMO_zero_iff.1 hT' (hηc j x) (hη j x) (hτ hθ j x).tsupport_subset
        (hτ0 hθ0 j x))
      (fun j x ↦ ‖F j x‖ₑ) (fun k y ↦ ‖G k y‖ₑ)
  have hnorm (f : 𝓢(V, ℂ)) : eLpNorm (fun x ↦ ‖f x‖ₑ) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_eNorm _ f.continuous.aestronglyMeasurable
  simpa only [hnorm, Real.coe_toNNReal D hD.le] using hle

/-- **The truncated `T(1)` theorem.** Let `V` be a real inner product space of dimension `n`, and
let `ψ` and `ψ'` be Schwartz functions with `∫ ψ = ∫ ψ' = 0`. There is `D`, depending on `V`, `δ`,
`N`, `ψ` and `ψ'`, with the following property. Let `B`, `θ` and `θ'` be as in
`TauCeti.exists_eNorm_apply_sum_sum_convolution_le`. Then, with
`g_j x = |(2 ^ j) ^ n| g (2 ^ j x)`, the value of `B` at `∑ j ∈ s, θ_j ⋆ (ψ_j ⋆ f)` and
`∑ k ∈ t, θ'_k ⋆ (ψ'_k ⋆ g)` is at most `D (C_K + C_W) ‖f‖₂ ‖g‖₂`, for all finite `s` and `t`. -/
theorem exists_norm_apply_sum_sum_convolution_le (δ : ℝ) (N : ℕ) {ψ ψ' : 𝓢(V, ℂ)}
    (hψ : ∫ x, ψ x = 0) (hψ' : ∫ x, ψ' x = 0) :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ}
      {θ θ' : 𝓢(V, ℂ)}, (∀ g, Continuous fun f ↦ B f g) → (∀ f, Continuous (B f)) →
      HasOffDiagKernel B K volume → IsStandardKernel K (finrank ℝ V) C_K δ →
      HasWeakBoundedness B N C_W →
      HasPairingOneBMO B K volume 0 → HasPairingOneBMO B.flip (fun u v ↦ K v u) volume 0 →
      IsNormalizedBump θ (max N 1) 0 1 → IsNormalizedBump θ' (max N 1) 0 1 → ∫ x, θ x = 0 →
      ∫ x, θ' x = 0 → ∀ (s t : Finset ℤ) (f g : 𝓢(V, ℂ)),
      letI P (θ ψ : 𝓢(V, ℂ)) (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) := convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero))
        (convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • ψ.dilate (zpow_ne_zero j two_ne_zero)) h)
      ‖B (∑ j ∈ s, P θ ψ j f) (∑ k ∈ t, P θ' ψ' k g)‖ ≤
        D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  obtain ⟨D, hD⟩ := exists_eNorm_apply_sum_sum_convolution_le (V := V) δ N
  obtain ⟨C, hC⟩ := ψ.exists_eLpNorm_eLpNorm_convolution_dilate_two_zpow_mul_le (F := ℂ) hψ
  obtain ⟨C', hC'⟩ := ψ'.exists_eLpNorm_eLpNorm_convolution_dilate_two_zpow_mul_le (F := ℂ) hψ'
  refine ⟨D * C * C', fun {B K C_K C_W θ θ'} hc₁ hc₂ hB hK hW hT hT' hθ hθ' hθ0 hθ0' s t f g ↦ ?_⟩
  have h := hD hc₁ hc₂ hB hK hW hT hT' hθ hθ' hθ0 hθ0' s t
    (fun j ↦ convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ j) ^ finrank ℝ V| • ψ.dilate (zpow_ne_zero j two_ne_zero)) f)
    (fun k ↦ convolution (lsmul ℂ ℂ)
      (|((2 : ℝ) ^ k) ^ finrank ℝ V| • ψ'.dilate (zpow_ne_zero k two_ne_zero)) g)
  have hcoe (k h : 𝓢(V, ℂ)) : ⇑(SchwartzMap.convolution (lsmul ℂ ℂ) k h) =
      MeasureTheory.convolution k h (lsmul ℂ ℂ) volume := funext (convolution_apply _ k h)
  simp only [hcoe] at h
  have hL (h : 𝓢(V, ℂ)) := h.memLp 2 two_ne_zero (μ := volume)
  have hfin (h : 𝓢(V, ℂ)) := (hL h).eLpNorm_ne_top
  have hCf := hC one_ne_zero (hL f)
  have hCg := hC' one_ne_zero (hL g)
  simp only [mul_one] at hCf hCg
  have hle := h.trans (mul_le_mul' (mul_le_mul' le_rfl hCf) hCg)
  have hW0 := hW.nonneg
  have hres := ENNReal.toReal_mono (by finiteness [hfin f, hfin g]) hle
  refine ((toReal_eNorm _).symm.trans_le hres).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

end TauCeti
