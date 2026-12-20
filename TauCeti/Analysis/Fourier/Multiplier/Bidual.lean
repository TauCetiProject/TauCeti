/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Duality
public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Duality of Fourier multiplier norms

The optimal multiplier norms of an operator-norm Bochner measurable symbol and its reflected
Banach adjoint coincide at conjugate finite exponents. This includes infinite multiplier norms
and requires neither reflexivity nor the Radon–Nikodým property. In particular it identifies
the scalar multiplier norms on a Banach space and its dual.

The full-core adjoint estimate is `eLpNorm_fourierInv_precomp_le`. For the reverse inequality,
the multiplier associated with the second adjoint restricts to the original multiplier on the
canonical bidual images. The bidual inclusions are isometries, so this restriction preserves
the bound. This restriction also works independently of duality, at every exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p q : ℝ≥0∞} {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- A bound for the pointwise second adjoint of a symbol restricts to the original symbol,
with the same constant, at every exponent. -/
theorem FourierMultiplierBound.of_precomp_precomp
    (h : FourierMultiplierBound (X := StrongDual ℂ (StrongDual ℂ X))
      (Y := StrongDual ℂ (StrongDual ℂ Y)) p
      (fun ξ ↦ (ContinuousLinearMap.precomp ℂ
        (ContinuousLinearMap.precomp ℂ (m ξ) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X) :
          StrongDual ℂ (StrongDual ℂ X) →L[ℂ] StrongDual ℂ (StrongDual ℂ Y))) C) :
    FourierMultiplierBound p m C := by
  let JX : X →ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ X) := NormedSpace.inclusionInDoubleDualLi ℂ
  let JY : Y →ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ Y) := NormedSpace.inclusionInDoubleDualLi ℂ
  have hnat (ξ : V) (x : X) :
      ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ (m ξ)) (JX x) =
        JY (m ξ x) :=
    precomp_precomp_inclusionInDoubleDual (m ξ) x
  have hm : IsFourierSymbol volume m := by
    obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
    refine isFourierSymbol_iff.mpr ⟨⟨B, ?_⟩, fun x ↦ ?_⟩
    · simpa only [norm_precomp] using hB
    · apply JY.isometry.isEmbedding.aestronglyMeasurable_comp_iff.mp
      simpa only [hnat] using (isFourierSymbol_iff.mp h.isFourierSymbol).2 (JX x)
  refine ⟨hm, fun {a} ha hap ↦ ?_⟩
  have hain : Integrable (fun ξ ↦ JX (a ξ)) := by
    simpa only [LinearIsometry.coe_toContinuousLinearMap] using
      ContinuousLinearMap.integrable_comp (E := StrongDual ℂ (StrongDual ℂ X))
        (𝕜 := ℂ) (𝕜' := ℂ) JX.toContinuousLinearMap ha
  have hapin : MemLp (fun x ↦ JX (𝓕⁻ a x)) p volume :=
    hap.congr_norm (F := StrongDual ℂ (StrongDual ℂ X))
      (JX.continuous.comp_aestronglyMeasurable hap.aestronglyMeasurable)
      (.of_forall fun x ↦ (JX.norm_map (𝓕⁻ a x)).symm)
  have hFi : 𝓕⁻ (fun ξ ↦ JX (a ξ)) = fun x ↦ JX (𝓕⁻ a x) :=
    funext (ContinuousLinearMap.fourierInv_comp (F := StrongDual ℂ (StrongDual ℂ X))
      JX.toContinuousLinearMap ha)
  have hFo : 𝓕⁻ (fun ξ ↦
      ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ (m ξ)) (JX (a ξ))) =
      fun x ↦ JY (𝓕⁻ (fun ξ ↦ m ξ (a ξ)) x) := by
    simp_rw [hnat]
    exact funext (ContinuousLinearMap.fourierInv_comp (F := StrongDual ℂ (StrongDual ℂ Y))
      JY.toContinuousLinearMap (hm.integrable_apply ha))
  obtain ⟨hout, hbound⟩ := h.memLp_and_eLpNorm_le hain (hFi.symm ▸ hapin)
  rw [hFo] at hout hbound
  rw [hFi, JX.eLpNorm_comp, JY.eLpNorm_comp] at hbound
  exact ⟨hout.of_comp_antilipschitzWith JY.isometry.uniformContinuous
    JY.isometry.antilipschitzWith JY.map_zero, hbound⟩

/-- The reflected adjoint symbol inherits the same multiplier bound at the conjugate finite
exponent. Operator-norm Bochner measurability suffices without reflexivity. -/
theorem FourierMultiplierBound.precomp [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (h : FourierMultiplierBound p m C) (hm : AEStronglyMeasurable m)
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    FourierMultiplierBound q (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) C := by
  have ham : AEStronglyMeasurable (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) := by
    simpa only [precompLinearIsometry_apply, Function.comp_def] using
      precompLinearIsometry.continuous.comp_aestronglyMeasurable
        (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h.isFourierSymbol).1
  have haB : ∀ᵐ ξ,
      ‖(ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)‖ ≤ B := by
    simpa only [norm_precomp] using
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hB
  have hs : IsFourierSymbol volume (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) :=
    isFourierSymbol_iff.mpr
      ⟨⟨B, haB⟩, fun φ ↦ (apply ℂ _ φ).continuous.comp_aestronglyMeasurable ham⟩
  refine ⟨hs, fun ha haq ↦ ?_⟩
  have hb := eLpNorm_fourierInv_precomp_le hp hq hm hB
    (fun _ hv hvp ↦ (h.memLp_and_eLpNorm_le hv hvp).2) ha haq
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').mpr ?_, hb⟩
  exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top haq.eLpNorm_lt_top)

/-- At conjugate finite exponents, a symbol and its reflected Banach adjoint have exactly
the same admissible multiplier constants. -/
theorem fourierMultiplierBound_precomp_iff [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hm : AEStronglyMeasurable m) (hp : p ≠ ∞) (hq : q ≠ ∞) :
    FourierMultiplierBound q (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) C ↔
      FourierMultiplierBound p m C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.precomp hm hp hq⟩
  have ham : AEStronglyMeasurable (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) := by
    simpa only [precompLinearIsometry_apply, Function.comp_def] using
      precompLinearIsometry.continuous.comp_aestronglyMeasurable
        (hm.comp_measurePreserving (Measure.measurePreserving_neg volume))
  have hd := h.precomp ham hq hp
  simp only [neg_neg] at hd
  exact hd.of_precomp_precomp

/-- The optimal multiplier norm equals that of the reflected Banach adjoint at the conjugate
finite exponent, including when either norm is infinite. -/
theorem fourierMultiplierNorm_precomp [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hm : AEStronglyMeasurable m) (hp : p ≠ ∞) (hq : q ≠ ∞) :
    fourierMultiplierNorm q (fun ξ ↦
      (ContinuousLinearMap.precomp ℂ (m (-ξ)) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)) =
        fourierMultiplierNorm p m := by
  apply le_antisymm
  · exact le_fourierMultiplierNorm_iff.mpr fun C h ↦ (h.precomp hm hp hq).norm_le
  · exact le_fourierMultiplierNorm_iff.mpr fun C h ↦
      ((fourierMultiplierBound_precomp_iff hm hp hq).mp h).norm_le

/-- A scalar symbol has the same optimal multiplier norm on a complex Banach space at `p`
and on its strong dual at the conjugate finite exponent `q`. -/
theorem fourierMultiplierNorm_scalar_dual [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    {s : V → ℂ} (hs : AEStronglyMeasurable s) (hp : p ≠ ∞) (hq : q ≠ ∞) :
    fourierMultiplierNorm q (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ (StrongDual ℂ X)) =
      fourierMultiplierNorm p (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ X) := by
  have hm := hs.smul_const (ContinuousLinearMap.id ℂ X)
  have hadj : (fun ξ ↦ (ContinuousLinearMap.precomp ℂ
      (s (-ξ) • ContinuousLinearMap.id ℂ X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) =
      fun ξ ↦ s (-ξ) • ContinuousLinearMap.id ℂ (StrongDual ℂ X) := by
    ext ξ φ x
    simp
  have h := fourierMultiplierNorm_precomp hm hp hq
  rw [hadj] at h
  exact (fourierMultiplierNorm_comp_neg (p := q)
    (fun ξ ↦ s ξ • ContinuousLinearMap.id ℂ (StrongDual ℂ X))).symm.trans h

end TauCeti
