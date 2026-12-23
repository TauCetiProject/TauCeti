/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Reciprocal
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Localized
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Removing the even Haar cutoff on a frequency band

On the reference band `(1/2, 1)`, the reciprocal Fourier transform of the even Haar
correlation defines a multiplier bounded by nine times the Hilbert multiplier bound.
The estimate combines the scalar reciprocal and derivative bounds with localization
by interval projections. It supplies the localized inverse cutoff needed to recover sharp
frequency bands from Haar convolutions on arbitrary complex Banach fibres.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The reciprocal even Haar cutoff cancels the Haar factor on the reference band,
leaving exactly the sharp interval projection. -/
theorem indicator_inv_fourier_shiftCorrelation_haarStep_smul_eq_intervalProjectionSymbol
    (ξ : ℝ) (x : X) :
    ((Ioo (1 / 2 : ℝ) 1).indicator (fun t ↦
      (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) t)⁻¹ •
        ContinuousLinearMap.id ℂ X) ξ)
      (𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) ξ • x) =
        intervalProjectionSymbol X (1 / 2) 1 ξ x := by
  by_cases hξ : (1 / 2 : ℝ) < ξ ∧ ξ < 1
  · have hpos : 0 < ‖𝓕 (fun y ↦ ((shiftCorrelation (E := ℝ) haarStep y : ℝ) : ℂ)) ξ‖ :=
      lt_of_lt_of_le (by positivity : 0 < 4 / Real.pi ^ 2)
        (le_norm_fourier_shiftCorrelation_haarStep (mem_Icc_of_Ioo hξ))
    rw [indicator_of_mem (s := Ioo (1 / 2 : ℝ) 1) hξ,
      intervalProjectionSymbol_apply, ite_eq_left hξ]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, inv_mul_cancel₀ (norm_pos_iff.mp hpos), one_smul]
  · rw [indicator_of_notMem (s := Ioo (1 / 2 : ℝ) 1) hξ,
      intervalProjectionSymbol_apply, ite_eq_right hξ]
    simp

variable [CompleteSpace X]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- The reciprocal even Haar cutoff, restricted to the reference band, costs at most nine
times the Hilbert multiplier bound. This holds for every complex Banach fibre and `1 ≤ p ≤ ∞`. -/
theorem FourierMultiplierBound.localized_inv_fourier_shiftCorrelation_haarStep
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) :
    FourierMultiplierBound p
      ((Ioo (1 / 2 : ℝ) 1).indicator (fun ξ ↦
        (𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹ •
          ContinuousLinearMap.id ℂ X)) (9 * C) := by
  let M : ℝ≥0 := ⟨Real.pi ^ 2 / 4, by positivity⟩
  let K : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  have hd {ξ : ℝ} (hξ : ξ ∈ Icc (1 / 2 : ℝ) 1) :=
    differentiableAt_inv_fourier_shiftCorrelation_haarStep hξ
  have hb := FourierMultiplierBound.localized_of_deriv_le
    (fun t ↦ h.intervalProjection_of_hilbert hp (1 / 2) t) hp
    (by norm_num : (1 / 2 : ℝ) ≤ 1) countable_empty
    (fun ξ hξ ↦ (hd hξ).continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ hd (mem_Icc_of_Ioo hξ.1))
    (M := M) (K := K) (norm_inv_fourier_shiftCorrelation_haarStep_le (by norm_num))
    (ae_restrict_of_forall_mem measurableSet_Icc
      (fun ξ hξ ↦ norm_deriv_inv_fourier_shiftCorrelation_haarStep_le hξ))
  apply hb.mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hnum : Real.pi ^ 2 / 4 + (1 - 1 / 2) * (2 * Real.pi) ≤ 9 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  dsimp only [M, K]
  exact_mod_cast hnum

/-- On the full inverse Fourier core, the sharp reference-band projection is bounded by the
input with the even Haar cutoff applied. In particular its `Lᵖ` membership follows from that
of the cutoff input, with no spatial integrability assumption on either inverse transform. -/
theorem FourierMultiplierBound.memLp_and_eLpNorm_intervalProjection_le_shiftCorrelation_haarStep
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) {g : ℝ → X} (hg : Integrable g)
    (hgp : MemLp (𝓕⁻ fun ξ ↦
      𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ • g ξ) p) :
    MemLp (𝓕⁻ fun ξ ↦ intervalProjectionSymbol X (1 / 2) 1 ξ (g ξ)) p ∧
      eLpNorm (𝓕⁻ fun ξ ↦ intervalProjectionSymbol X (1 / 2) 1 ξ (g ξ)) p volume ≤
        (9 * C : ℝ≥0) * eLpNorm (𝓕⁻ fun ξ ↦
          𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ • g ξ) p volume := by
  set k : ℝ → ℂ := fun t ↦ (shiftCorrelation (E := ℝ) haarStep t : ℂ) with hk_def
  have hk : Integrable k := (integrable_shiftCorrelation integrable_haarStep).ofReal
  have hkg : Integrable (fun ξ ↦ 𝓕 k ξ • g ξ) :=
    hg.bdd_smul (∫ t, ‖k t‖) hk.continuous_fourier.aestronglyMeasurable
      (Filter.Eventually.of_forall (Real.norm_fourier_le_integral_norm k))
  have heq (ξ : ℝ) :=
    indicator_inv_fourier_shiftCorrelation_haarStep_smul_eq_intervalProjectionSymbol ξ (g ξ)
  have hloc : FourierMultiplierBound p
      ((Ioo (1 / 2 : ℝ) 1).indicator (fun ξ ↦ (𝓕 k ξ)⁻¹ • ContinuousLinearMap.id ℂ X))
      (9 * C) := by
    simpa only [hk_def] using h.localized_inv_fourier_shiftCorrelation_haarStep hp
  simpa only [hk_def, heq] using hloc.memLp_and_eLpNorm_le hkg hgp

end TauCeti
