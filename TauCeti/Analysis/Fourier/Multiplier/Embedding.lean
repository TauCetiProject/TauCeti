/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Fourier multiplier bounds on isometrically embedded fibres

A Fourier multiplier bound is unchanged when the symbol is postcomposed with a linear isometry
of the target fibre (`TauCeti.fourierMultiplierBound_linearIsometry_comp_iff`), and so is the
multiplier norm (`TauCeti.fourierMultiplierNorm_linearIsometry_comp`): the inverse Fourier
transform commutes with the isometry, which preserves the `Lᵖ` seminorm and membership in `Lᵖ`.

Consequently a bound on larger fibres restricts to the original fibres along maps that intertwine
the two symbols. If `n ξ ∘ J_X = J_Y ∘ m ξ` almost everywhere, with `J_X` bounded and `J_Y` a
linear isometry, then a bound `C` for `n` gives the bound `C ‖J_X‖` for `m`
(`TauCeti.FourierMultiplierBound.of_comp_eq_linearIsometry_comp`). No complemented copy of the
smaller fibre and no reflexivity is required. For instance the canonical inclusions into the
biduals intertwine a symbol with its second Banach adjoint.

For a scalar symbol `s`, every linear isometry `X → X'` intertwines `s • id_X` and `s • id_X'`,
so the scalar multiplier norm on a fibre is at most its norm on any space containing that fibre
isometrically (`TauCeti.fourierMultiplierNorm_smul_id_le_of_linearIsometry`). Combined with the
duality of scalar multiplier norms in `TauCeti.Analysis.Fourier.Multiplier.Bidual`, this bounds
the scalar multiplier norm on a space embedded isometrically in a dual space `X⋆`, at the
conjugate exponent, by the norm on `X`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y X' Y' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X'] [NormedSpace ℂ X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [NormedSpace ℂ Y'] [CompleteSpace Y']
  {p : ℝ≥0∞} {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- Postcomposing a symbol with a linear isometry of the target fibre does not change its
admissible Fourier multiplier bounds. -/
@[simp]
theorem fourierMultiplierBound_linearIsometry_comp_iff (J : Y →ₗᵢ[ℂ] Y') :
    FourierMultiplierBound p (fun ξ ↦ J.toContinuousLinearMap.comp (m ξ)) C ↔
      FourierMultiplierBound p m C := by
  constructor
  · intro h
    have hm : IsFourierSymbol volume m := by
      obtain ⟨⟨B, hB⟩, hmeas⟩ := isFourierSymbol_iff.mp h.isFourierSymbol
      refine isFourierSymbol_iff.mpr ⟨⟨B, ?_⟩, fun x ↦ ?_⟩
      · simpa only [LinearIsometry.norm_toContinuousLinearMap_comp] using hB
      · exact J.isometry.isEmbedding.aestronglyMeasurable_comp_iff.mp (hmeas x)
    refine ⟨hm, fun {a} ha hap ↦ ?_⟩
    -- The inverse Fourier transform commutes with the isometry.
    have hF : 𝓕⁻ (fun ξ ↦ J.toContinuousLinearMap.comp (m ξ) (a ξ)) =
        fun x ↦ J (𝓕⁻ (fun ξ ↦ m ξ (a ξ)) x) :=
      funext (J.toContinuousLinearMap.fourierInv_comp (hm.integrable_apply ha))
    obtain ⟨hout, hle⟩ := h.memLp_and_eLpNorm_le ha hap
    rw [hF] at hout hle
    rw [J.eLpNorm_comp] at hle
    exact ⟨hout.of_comp_antilipschitzWith J.isometry.uniformContinuous
      J.isometry.antilipschitzWith J.map_zero, hle⟩
  · intro h
    refine ((J.toContinuousLinearMap.fourierMultiplierBound_const (V := V)).comp h).mono ?_
    exact mul_le_of_le_one_left C.coe_nonneg (mod_cast J.norm_toContinuousLinearMap_le)

/-- Postcomposing a symbol with a linear isometry of the target fibre does not change its
Fourier multiplier norm. -/
theorem fourierMultiplierNorm_linearIsometry_comp (J : Y →ₗᵢ[ℂ] Y') (m : V → X →L[ℂ] Y) :
    fourierMultiplierNorm p (fun ξ ↦ J.toContinuousLinearMap.comp (m ξ)) =
      fourierMultiplierNorm p m := by
  refine le_antisymm (le_fourierMultiplierNorm_iff.mpr fun C h ↦ ?_)
    (le_fourierMultiplierNorm_iff.mpr fun C h ↦ ?_)
  · exact ((fourierMultiplierBound_linearIsometry_comp_iff J).mpr h).norm_le
  · exact ((fourierMultiplierBound_linearIsometry_comp_iff J).mp h).norm_le

/-- **Restriction to embedded fibres.** Let `J_X : X → X'` be bounded and `J_Y : Y → Y'` a
linear isometry such that `n ξ ∘ J_X = J_Y ∘ m ξ` for almost every `ξ`. A Fourier multiplier
bound `C` for `n` gives the bound `C ‖J_X‖` for `m`. -/
theorem FourierMultiplierBound.of_comp_eq_linearIsometry_comp {n : V → X' →L[ℂ] Y'}
    (h : FourierMultiplierBound p n C) (JX : X →L[ℂ] X') (JY : Y →ₗᵢ[ℂ] Y')
    (hnm : ∀ᵐ ξ, (n ξ).comp JX = JY.toContinuousLinearMap.comp (m ξ)) :
    FourierMultiplierBound p m (C * ‖JX‖₊) :=
  (fourierMultiplierBound_linearIsometry_comp_iff JY).mp
    ((h.comp (JX.fourierMultiplierBound_const (V := V))).congr hnm)

/-- **Scalar multipliers on an isometrically embedded fibre.** The scalar Fourier multiplier
norm of `s` on `X` is at most its norm on any space `X'` containing `X` isometrically. -/
theorem fourierMultiplierNorm_smul_id_le_of_linearIsometry (J : X →ₗᵢ[ℂ] X') (s : V → ℂ) :
    fourierMultiplierNorm p (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ X) ≤
      fourierMultiplierNorm p (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ X') := by
  refine le_fourierMultiplierNorm_iff.mpr fun C h ↦ ?_
  have hJ := h.of_comp_eq_linearIsometry_comp (m := fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ X)
    J.toContinuousLinearMap J (.of_forall fun ξ ↦ by ext x; simp)
  exact (hJ.mono (mul_le_of_le_one_right C.coe_nonneg
    (mod_cast J.norm_toContinuousLinearMap_le))).norm_le

end TauCeti
