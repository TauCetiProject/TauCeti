/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Linear coordinate invariance of Banach-valued Fourier multiplier bounds

An invertible real linear change of frequency coordinates preserves every admissible constant
in a Fourier multiplier estimate. Both input and output inverse Fourier seminorms acquire the
same determinant factor, so this applies to arbitrary complex Banach fibres, including
discontinuous symbols. In particular the change of coordinates can mix directions, as needed
when transporting Euclidean multipliers to the dual of an arbitrary full-rank lattice.

The estimates use the full inverse Fourier core: all integrable frequency data whose inverse
transform belongs to `Lᵖ`. They therefore apply before constructing a bounded extension and
impose no spatial `L¹` assumption. The covariance itself requires no regularity of the symbol;
uniform essential boundedness and strong measurability on each vector ensure that the
multiplied frequency data are integrable when the estimates are used for bounded multipliers.

Linear isometries also transport the full multiplier condition and its optimal norm between
frequency spaces with different underlying types. This permits orthogonal decompositions of
frequency space without choosing a basis for its orthogonal complement.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Sections 5.2–5.3.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p C : ℝ≥0∞} {m : V → X →L[ℂ] Y}

/-- A bound on the full inverse Fourier core passes, with the same constant, to composition
of the symbol with any invertible real linear change of frequency coordinates. -/
theorem eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le
    (hm : ∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume)
    (A : V ≃L[ℝ] V) {g : V → X} (hg : Integrable g)
    (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (𝓕⁻ fun ξ ↦ m (A ξ) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume := by
  let v : V → X := g ∘ A.symm
  have hv : Integrable v := memLp_one_iff_integrable.1
    ((memLp_one_iff_integrable.2 hg).comp_continuousLinearEquiv A.symm)
  have hvp : MemLp (𝓕⁻ v) p volume := by
    simpa [v, Function.comp_def] using hgp.fourierInv_comp_affine A.symm 0
  have h := hm v hv hvp
  have hout : (fun ξ ↦ m ξ (v ξ)) = (fun ξ ↦ m (A ξ) (g ξ)) ∘ A.symm := by
    ext ξ
    simp [v]
  rw [hout, A.symm.eLpNorm_fourierInv_comp, A.symm.eLpNorm_fourierInv_comp g] at h
  have hdet : LinearMap.det (A.symm : V →ₗ[ℝ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.symm.toLinearEquiv).ne_zero
  have hK := Real.rpow_pos_of_pos (abs_pos.2 hdet) ((1 / p).toReal - 1)
  rw [mul_left_comm C] at h
  exact (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.2 hK))
    ENNReal.ofReal_ne_top).1 h

/-- Invertible real linear changes of frequency coordinates preserve exactly the admissible
constants in the full-core `Lᵖ` multiplier estimate, including both extended endpoints. -/
theorem eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le_iff
    (m : V → X →L[ℂ] Y) (A : V ≃L[ℝ] V) :
    (∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m (A ξ) (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) ↔
    (∀ g : V → X, Integrable g → MemLp (𝓕⁻ g) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) := by
  constructor
  · intro hm g hg hgp
    simpa using eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le hm A.symm hg hgp
  · intro hm g hg hgp
    exact eLpNorm_fourierInv_symbol_comp_continuousLinearEquiv_le hm A hg hgp

end TauCeti

namespace TauCeti

variable {V W X Y : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {m : V → X →L[ℂ] Y} {C : ℝ≥0}

/-- Transporting a symbol along a linear isometry between Euclidean frequency spaces
preserves every full-core multiplier bound, including at the extended endpoints. -/
theorem FourierMultiplierBound.comp_linearIsometryEquiv
    (h : FourierMultiplierBound p m C) (A : W ≃ₗᵢ[ℝ] V) :
    FourierMultiplierBound p (m ∘ A) C := by
  refine ⟨h.isFourierSymbol.comp_quasiMeasurePreserving
    A.measurePreserving.quasiMeasurePreserving, fun {g} hg hgp ↦ ?_⟩
  have hcov : 𝓕⁻ (g ∘ A.symm) = 𝓕⁻ g ∘ A.symm :=
    funext (Real.fourierInv_comp_linearIsometry A.symm g)
  have hv : Integrable (g ∘ A.symm) :=
    A.symm.measurePreserving.integrable_comp_of_integrable hg
  have hvp : MemLp (𝓕⁻ (g ∘ A.symm)) p volume := by
    rw [hcov]
    exact hgp.comp_measurePreserving A.symm.measurePreserving
  obtain ⟨hout, hle⟩ := h.memLp_and_eLpNorm_le hv hvp
  have heq : (fun ξ ↦ m ξ ((g ∘ A.symm) ξ)) =
      (fun ξ ↦ m (A ξ) (g ξ)) ∘ A.symm := by
    ext ξ
    simp
  have hcov' : 𝓕⁻ ((fun ξ ↦ m (A ξ) (g ξ)) ∘ A.symm) =
      𝓕⁻ (fun ξ ↦ m (A ξ) (g ξ)) ∘ A.symm :=
    funext (Real.fourierInv_comp_linearIsometry A.symm _)
  rw [heq, hcov'] at hout hle
  rw [hcov] at hle
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, A.symm_apply_apply] using
      hout.comp_measurePreserving A.measurePreserving
  · have hi : Integrable (fun ξ ↦ m (A ξ) (g ξ)) :=
      (h.isFourierSymbol.comp_quasiMeasurePreserving
        A.measurePreserving.quasiMeasurePreserving).integrable_apply hg
    rwa [eLpNorm_comp_measurePreserving hi.continuous_fourierInv.aestronglyMeasurable
      A.symm.measurePreserving,
      eLpNorm_comp_measurePreserving hg.continuous_fourierInv.aestronglyMeasurable
        A.symm.measurePreserving] at hle

/-- Linear isometries of frequency spaces preserve exactly the admissible multiplier
constants, even when the spaces have different underlying types. -/
@[simp]
theorem fourierMultiplierBound_comp_linearIsometryEquiv_iff (m : V → X →L[ℂ] Y)
    (A : W ≃ₗᵢ[ℝ] V) :
    FourierMultiplierBound p (m ∘ A) C ↔ FourierMultiplierBound p m C := by
  constructor
  · intro h
    simpa only [Function.comp_assoc, A.self_comp_symm, Function.comp_id] using
      h.comp_linearIsometryEquiv A.symm
  · exact fun h ↦ h.comp_linearIsometryEquiv A

/-- The optimal Fourier multiplier norm is unchanged under a linear isometry of
Euclidean frequency spaces, including when it is infinite. -/
@[simp]
theorem fourierMultiplierNorm_comp_linearIsometryEquiv (m : V → X →L[ℂ] Y)
    (A : W ≃ₗᵢ[ℝ] V) :
    fourierMultiplierNorm p (m ∘ A) = fourierMultiplierNorm p m := by
  simp only [fourierMultiplierNorm_def, iInf_subtype,
    fourierMultiplierBound_comp_linearIsometryEquiv_iff]

end TauCeti
