/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution.ApproximateIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.ReproducingFormula
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Bump
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.LargeScale
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Truncation

/-!
# The `T(1)` theorem in the case `T1 = T*1 = 0`

Let `B` be a separately continuous bilinear form on Schwartz functions with the weak boundedness
property and with an off-diagonal kernel that is a standard kernel, and let `T1 = T*1 = 0`. This
file proves that `B` is bounded on `L²`
(`TauCeti.exists_norm_apply_le_mul_eLpNorm_two_of_hasPairingOneBMO_zero`).

The reproducing formula `TauCeti.sum_Ico_convolution_dilate_two_zpow_eq_sub` writes
`Φ_{2 ^ J} ⋆ f - Φ_{2 ^ (-J)} ⋆ f` as a finite sum over the scales, on which
`TauCeti.exists_norm_apply_sum_sum_convolution_le` bounds `B` uniformly in `J`. As `J → ∞` the first
term tends to `f` in the Schwartz space, and the contribution of the second to `B` tends to `0`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Module SchwartzMap
open scoped NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}

/-- The reproducing formula summed over the scales, with `θ` a normalized bump of order `N`. -/
private theorem exists_sum_convolution_eq_sub (N : ℕ) :
    ∃ Φ ψ θ : 𝓢(V, ℂ), HasCompactSupport Φ ∧ ∫ x, Φ x = 1 ∧ ∫ x, ψ x = 0 ∧ ∫ x, θ x = 0 ∧
      IsNormalizedBump θ N 0 1 ∧ ∀ (J : ℕ) (h : 𝓢(V, ℂ)),
        ∑ j ∈ Finset.Ico (-J : ℤ) J, convolution (lsmul ℂ ℂ)
          (|((2 : ℝ) ^ j) ^ finrank ℝ V| • θ.dilate (zpow_ne_zero j two_ne_zero))
          (convolution (lsmul ℂ ℂ)
            (|((2 : ℝ) ^ j) ^ finrank ℝ V| • ψ.dilate (zpow_ne_zero j two_ne_zero)) h) =
        convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (J : ℤ)) ^ finrank ℝ V| •
          Φ.dilate (zpow_ne_zero (J : ℤ) two_ne_zero)) h -
        convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (-J : ℤ)) ^ finrank ℝ V| •
          Φ.dilate (zpow_ne_zero (-J : ℤ) two_ne_zero)) h := by
  obtain ⟨Φ, ψ, θ, hΦs, -, hθs, hΦ, hψ, hθ, h⟩ :=
    exists_convolution_dilate_two_mul_sub_eq.{_, 0} (E := V) one_pos
  obtain ⟨a, ha, hθa⟩ := θ.exists_isNormalizedBump_inv_smul N one_pos hθs
  -- The factors `a⁻¹` and `a` of the two kernels cancel.
  have hs (b k : ℝ) (φ g : 𝓢(V, ℂ)) {c : ℝ} (hc : c ≠ 0) :
      convolution (lsmul ℂ ℂ) (k • (b • φ).dilate hc) g =
        b • convolution (lsmul ℂ ℂ) (k • φ.dilate hc) g := by
    have h : k • (b • φ).dilate hc = b • k • φ.dilate hc := by
      ext x
      simp only [dilate_apply, smul_apply]
      exact smul_comm k b _
    rw [h, LinearMap.map_smul_of_tower _ b, FunLike.coe_smul, Pi.smul_apply]
  refine ⟨Φ, a • ψ, a⁻¹ • θ, (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _)
    (hΦs.trans ball_subset_closedBall), hΦ, by simp [integral_const_mul, hψ],
    by simp [integral_const_mul, hθ], hθa, fun J f ↦
    sum_Ico_convolution_dilate_two_zpow_eq_sub (fun {c} hc ↦ ?_) (by omega)⟩
  rw [hs a⁻¹, hs a, ContinuousLinearMap.map_smul_of_tower _ a, inv_smul_smul₀ ha.ne']
  exact h hc f

/-- If the values of `B` at `Φ_{2 ^ J} ⋆ f - Φ_{2 ^ (-J)} ⋆ f` and `g` are bounded by `C` for all
`J : ℕ`, then `‖B f g‖ ≤ C`: the first term tends to `f`, the second does not contribute. -/
private theorem norm_apply_le_of_forall_norm_apply_sub_le [Nontrivial V] {K : V → V → ℂ}
    {C_K : ℝ≥0} {N : ℕ} {C_W C : ℝ} {Φ f g : 𝓢(V, ℂ)} (hB : HasOffDiagKernel B K volume)
    (hK : ∀ x y, x ≠ y → ‖K x y‖ ≤ C_K / dist x y ^ (finrank ℝ V : ℝ))
    (hW : HasWeakBoundedness B N C_W) (hBc : Continuous fun f ↦ B f g) (hΦ : ∫ x, Φ x = 1)
    (hΦs : HasCompactSupport Φ) (hg : HasCompactSupport g)
    (h : ∀ J : ℕ, ‖B (convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (J : ℤ)) ^ finrank ℝ V| •
        Φ.dilate (zpow_ne_zero (J : ℤ) two_ne_zero)) f -
      convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (-J : ℤ)) ^ finrank ℝ V| •
        Φ.dilate (zpow_ne_zero (-J : ℤ) two_ne_zero)) f) g‖ ≤ C) : ‖B f g‖ ≤ C := by
  have h₁ : Tendsto (fun J : ℕ ↦ convolution (lsmul ℂ ℂ) (|((2 : ℝ) ^ (J : ℤ)) ^ finrank ℝ V| •
      Φ.dilate (zpow_ne_zero (J : ℤ) two_ne_zero)) f) atTop (𝓝 f) := by
    refine tendsto_convolution_dilate hΦ f _ (.mono_right ?_ IsOrderBornology.atTop_le_cobounded)
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  have h₂ : Tendsto (fun J : ℕ ↦ (2 : ℝ) ^ (-J : ℤ)) atTop (𝓝 0) := by
    simpa [zpow_neg, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  have h₃ := ((hBc.tendsto f).comp h₁).sub
    (hB.tendsto_apply_convolution_dilate_zero hK hW hBc hΦs hg f
      (c := fun J : ℕ ↦ (2 : ℝ) ^ (-J : ℤ)) (fun J ↦ zpow_ne_zero (-J : ℤ) two_ne_zero) h₂)
  rw [sub_zero] at h₃
  exact le_of_tendsto' h₃.norm fun J ↦ by
    simpa only [Function.comp_apply, map_sub B, LinearMap.sub_apply] using h J

/-- **The `T(1)` theorem for `T1 = T*1 = 0`.** Let `V` be a real inner product space of dimension
`n ≥ 1`. There is `D`, depending on `V`, `δ` and `N`, with the following property. Let the bilinear
form `B` be continuous in each variable, have the off-diagonal kernel `K`, a standard kernel with
constant `C_K` and exponent `δ`, and be weakly bounded of order `N` with constant `C_W`. Suppose
that `T1 = 0` and `T*1 = 0`, that is `TauCeti.HasPairingOneBMO` with the constant `0`. Then
`‖B f g‖ ≤ D (C_K + C_W) ‖f‖₂ ‖g‖₂` for all Schwartz functions `f` and `g`. -/
theorem exists_norm_apply_le_mul_eLpNorm_two_of_hasPairingOneBMO_zero [Nontrivial V] (δ : ℝ)
    (N : ℕ) :
    ∃ D : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K : ℝ≥0} {C_W : ℝ},
      (∀ g, Continuous fun f ↦ B f g) → (∀ f, Continuous (B f)) →
      HasOffDiagKernel B K volume → IsStandardKernel K (finrank ℝ V) C_K δ →
      HasWeakBoundedness B N C_W →
      HasPairingOneBMO B K volume 0 → HasPairingOneBMO B.flip (fun u v ↦ K v u) volume 0 →
      ∀ f g : 𝓢(V, ℂ),
        ‖B f g‖ ≤ D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
  obtain ⟨Φ, ψ, θ, hΦs, hΦ, hψ, hθ0, hθ, hsum⟩ := exists_sum_convolution_eq_sub (V := V) (max N 1)
  obtain ⟨D, hD⟩ := exists_norm_apply_sum_sum_convolution_le δ N hψ hψ
  refine ⟨D, fun {B K C_K C_W} hc₁ hc₂ hB hK hW hT hT' f g ↦ ?_⟩
  have hΦc (j : ℤ) {h : 𝓢(V, ℂ)} (hh : HasCompactSupport h) :
      HasCompactSupport (SchwartzMap.convolution (lsmul ℂ ℂ)
        (|((2 : ℝ) ^ j) ^ finrank ℝ V| • Φ.dilate (zpow_ne_zero j two_ne_zero)) h) := by
    rw [funext (convolution_apply _ _ h), FunLike.coe_smul, coe_dilate]
    exact ((hΦs.comp_smul (zpow_ne_zero j two_ne_zero)).smul_left (f := fun _ ↦ _)).convolution _ hh
  -- For compactly supported `f` and `g` pass to the limit in both variables.
  have key {f g : 𝓢(V, ℂ)} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
      ‖B f g‖ ≤ D * (C_K + C_W) * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal := by
    refine norm_apply_le_of_forall_norm_apply_sub_le hB hK.norm_le hW (hc₁ g) hΦ hΦs hg fun J ↦ ?_
    rw [← LinearMap.flip_apply B]
    refine norm_apply_le_of_forall_norm_apply_sub_le (hB.flip hK.continuousOn_uncurry)
      hK.swap.norm_le hW.flip (hc₂ _) hΦ hΦs ((hΦc J hf).sub (hΦc (-J) hf)) fun I ↦ ?_
    have h := hD hc₁ hc₂ hB hK hW hT hT' hθ hθ hθ0 hθ0 (Finset.Ico (-J : ℤ) J)
      (Finset.Ico (-I : ℤ) I) f g
    simp only [hsum] at h
    simpa only [LinearMap.flip_apply] using h
  simp only [← norm_toLp] at key ⊢
  refine dense_hasCompactSupport.induction (fun f hf ↦ ?_) (isClosed_le (hc₁ g).norm
    ((continuous_const.mul (continuous_toLp (p := 2)).norm).mul continuous_const)) f
  exact dense_hasCompactSupport.induction (fun g hg ↦ key hf hg) (isClosed_le (hc₂ f).norm
    (continuous_const.mul (continuous_toLp (p := 2)).norm)) g

end TauCeti
