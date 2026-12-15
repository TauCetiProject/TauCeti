/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Modulation invariance of Fourier multiplier norms

Multiplying an operator-valued symbol by a character `𝐞 ⟪·, c⟫` preserves `IsFourierSymbol`,
every `FourierMultiplierBound` and the optimal norm `fourierMultiplierNorm`. On the physical
side the new multiplier is the old one followed by the translation `g ↦ fun x ↦ g (x + c)` (by
`-c`, as in `fourierInv_fourierChar_smul`), and translations preserve `Lᵖ` seminorms. The
statements hold for arbitrary complex Banach fibres and every exponent, including when the
multiplier norm is infinite.

Together with the affine invariance in `TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables`
this gives invariance of the multiplier norm under modulation, translation and invertible linear
changes of variables of the symbol.

## Main declarations

* `TauCeti.IsFourierSymbol.fourierChar_smul`: a modulated symbol is a symbol.
* `TauCeti.FourierMultiplierBound.fourierChar_smul`,
  `TauCeti.fourierMultiplierBound_fourierChar_smul_iff`: modulation preserves the admissible
  multiplier constants.
* `TauCeti.fourierMultiplierNorm_fourierChar_smul`: modulation preserves the multiplier norm.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti

/-- Multiplying a Fourier symbol by the character `𝐞 ⟪·, c⟫` gives a Fourier symbol, for any
measure on the frequency space. -/
theorem IsFourierSymbol.fourierChar_smul {V X Y : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {μ : Measure V} {m : V → X →L[ℂ] Y} (hm : IsFourierSymbol μ m) (c : V) :
    IsFourierSymbol μ fun ξ ↦ (𝐞 ⟪ξ, c⟫ : ℂ) • m ξ := by
  obtain ⟨⟨B, hB⟩, hmx⟩ := isFourierSymbol_iff.mp hm
  refine isFourierSymbol_iff.mpr ⟨⟨B, ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hB] with ξ hξ
    rwa [norm_smul, Circle.norm_coe, one_mul]
  · exact (by fun_prop : Continuous fun ξ : V ↦ (𝐞 ⟪ξ, c⟫ : ℂ)).aestronglyMeasurable.smul (hmx x)

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- Multiplying the symbol by the character `𝐞 ⟪·, c⟫` preserves a multiplier bound. On the
physical side this composes the multiplier with the translation `g ↦ fun x ↦ g (x + c)`. -/
theorem FourierMultiplierBound.fourierChar_smul (h : FourierMultiplierBound p m C) (c : V) :
    FourierMultiplierBound p (fun ξ ↦ (𝐞 ⟪ξ, c⟫ : ℂ) • m ξ) C := by
  refine fourierMultiplierBound_iff.mpr ⟨h.isFourierSymbol.fourierChar_smul c, fun a ha hap ↦ ?_⟩
  have htr : (𝓕⁻ fun ξ ↦ ((𝐞 ⟪ξ, c⟫ : ℂ) • m ξ) (a ξ)) =
      fun x ↦ 𝓕⁻ (fun ξ ↦ m ξ (a ξ)) (x + c) := by
    ext x
    simpa only [FunLike.coe_smul, Pi.smul_apply, Circle.smul_def] using
      fourierInv_fourierChar_smul (fun ξ ↦ m ξ (a ξ)) c x
  obtain ⟨hmp, hle⟩ := h.memLp_and_eLpNorm_le ha hap
  rw [htr]
  exact ⟨hmp.comp_measurePreserving (measurePreserving_add_right _ c),
    (eLpNorm_comp_add_right _ c).trans_le hle⟩

/-- Multiplying the symbol by a character preserves exactly the admissible multiplier
constants. -/
@[simp]
theorem fourierMultiplierBound_fourierChar_smul_iff (c : V) :
    FourierMultiplierBound p (fun ξ ↦ (𝐞 ⟪ξ, c⟫ : ℂ) • m ξ) C ↔ FourierMultiplierBound p m C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.fourierChar_smul c⟩
  convert h.fourierChar_smul (-c) using 2 with ξ
  simp [smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]

/-- **Modulation invariance**: multiplying the symbol by the character `𝐞 ⟪·, c⟫` does not
change the multiplier norm, whether or not it is finite. -/
@[simp]
theorem fourierMultiplierNorm_fourierChar_smul (m : V → X →L[ℂ] Y) (c : V) :
    fourierMultiplierNorm p (fun ξ ↦ (𝐞 ⟪ξ, c⟫ : ℂ) • m ξ) = fourierMultiplierNorm p m := by
  simp only [fourierMultiplierNorm_def, iInf_subtype, fourierMultiplierBound_fourierChar_smul_iff]

end TauCeti
