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
import Mathlib.MeasureTheory.Integral.Prod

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
frequency space without choosing a basis for its orthogonal complement. Finite randomized
families acting on a common input retain the same estimate under these isometries, with
a.e. strongly measurable coefficients on any s-finite measure space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Sections 5.2–5.3 and proof of Theorem 5.5.10.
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

section Randomized

variable {E D Ω ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] [Fintype ι]
  {r : ι → Ω → ℂ}

omit [CompleteSpace X] in
private theorem integrable_memLp_fourierInv_comp_linearIsometryEquiv
    (A : D ≃ₗᵢ[ℝ] E) {a : D → X} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) p volume) :
    Integrable (a ∘ A.symm) ∧ MemLp (𝓕⁻ (a ∘ A.symm)) p volume := by
  refine ⟨A.symm.measurePreserving.integrable_comp_of_integrable ha, ?_⟩
  rw [funext (Real.fourierInv_comp_linearIsometry A.symm a)]
  exact hap.comp_measurePreserving A.symm.measurePreserving

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A randomized estimate on the full inverse Fourier core is invariant under a linear
isometry of the frequency domain. The spatial and random measures remain separate. -/
theorem eLpNorm_randomized_fourierInv_comp_linearIsometryEquiv_le
    {m : ι → E → X →L[ℂ] Y} (hm : ∀ i, IsFourierSymbol volume (m i))
    (hr : ∀ i, AEStronglyMeasurable (r i) ν)
    (h : ∀ (a : E → X), Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (fun z : E × Ω ↦ ∑ i, r i z.2 •
        𝓕⁻ (fun ξ ↦ m i ξ (a ξ)) z.1) p (volume.prod ν) ≤
          C * eLpNorm (𝓕⁻ a) p volume)
    (A : D ≃ₗᵢ[ℝ] E) {a : D → X} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) p volume) :
    eLpNorm (fun z : D × Ω ↦ ∑ i, r i z.2 •
      𝓕⁻ (fun ξ ↦ m i (A ξ) (a ξ)) z.1) p (volume.prod ν) ≤
        C * eLpNorm (𝓕⁻ a) p volume := by
  have hcov : 𝓕⁻ (a ∘ A.symm) = 𝓕⁻ a ∘ A.symm :=
    funext (Real.fourierInv_comp_linearIsometry A.symm a)
  obtain ⟨hai, hapi⟩ := integrable_memLp_fourierInv_comp_linearIsometryEquiv A ha hap
  have hb := h _ hai hapi
  have hout (i : ι) : Integrable (fun ξ ↦ m i (A ξ) (a ξ)) :=
    ((hm i).comp_quasiMeasurePreserving
      A.measurePreserving.quasiMeasurePreserving).integrable_apply ha
  have hmeas : AEStronglyMeasurable (fun z : D × Ω ↦ ∑ i, r i z.2 •
      𝓕⁻ (fun ξ ↦ m i (A ξ) (a ξ)) z.1) (volume.prod ν) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hr i).comp_snd.smul (hout i).continuous_fourierInv.aestronglyMeasurable.comp_fst
  have heq (i : ι) : (fun ξ ↦ m i ξ ((a ∘ A.symm) ξ)) =
      (fun ξ ↦ m i (A ξ) (a ξ)) ∘ A.symm := by ext ξ; simp
  simp_rw [heq, Real.fourierInv_comp_linearIsometry] at hb
  rw [hcov, eLpNorm_comp_measurePreserving ha.continuous_fourierInv.aestronglyMeasurable
    A.symm.measurePreserving] at hb
  simpa only [Function.comp_def, Prod.map_apply, id_eq] using
    (eLpNorm_comp_measurePreserving hmeas
      (A.symm.measurePreserving.prod (MeasurePreserving.id ν))).symm.trans_le hb

end Randomized

/-- Transporting a symbol along a linear isometry between Euclidean frequency spaces
preserves every full-core multiplier bound, including at the extended endpoints. -/
theorem FourierMultiplierBound.comp_linearIsometryEquiv
    (h : FourierMultiplierBound p m C) (A : W ≃ₗᵢ[ℝ] V) :
    FourierMultiplierBound p (m ∘ A) C := by
  have hm := h.isFourierSymbol.comp_quasiMeasurePreserving
    A.measurePreserving.quasiMeasurePreserving
  refine ⟨hm, fun {g} hg hgp ↦ ?_⟩
  have hle := eLpNorm_randomized_fourierInv_comp_linearIsometryEquiv_le
    (ι := Unit) (ν := Measure.dirac ()) (r := fun _ _ ↦ 1)
    (fun _ ↦ h.isFourierSymbol) (fun _ ↦ aestronglyMeasurable_const)
    (fun b hb hbp ↦ by
      simpa only [Fintype.sum_unique, one_smul, Function.comp_def] using
        (eLpNorm_comp_measurePreserving
          (h.isFourierSymbol.integrable_apply hb).continuous_fourierInv.aestronglyMeasurable
          (measurePreserving_fst (ν := Measure.dirac ()))).trans_le
            (h.memLp_and_eLpNorm_le hb hbp).2) A hg hgp
  simp only [Function.comp_def] at hm
  simp only [Fintype.sum_unique, one_smul] at hle
  have hnorm := (eLpNorm_comp_measurePreserving
    (hm.integrable_apply hg).continuous_fourierInv.aestronglyMeasurable
    (measurePreserving_fst (ν := Measure.dirac ()))).symm.trans_le hle
  -- Transport membership separately: at exponent zero the seminorm does not determine it.
  obtain ⟨hv, hvp⟩ := integrable_memLp_fourierInv_comp_linearIsometryEquiv A hg hgp
  have hout := (h.memLp_and_eLpNorm_le hv hvp).1
  have heq : (fun ξ ↦ m ξ ((g ∘ A.symm) ξ)) =
      (fun ξ ↦ m (A ξ) (g ξ)) ∘ A.symm := by ext ξ; simp
  rw [heq, funext (Real.fourierInv_comp_linearIsometry A.symm _)] at hout
  exact ⟨by simpa only [Function.comp_def, A.symm_apply_apply] using
    hout.comp_measurePreserving A.measurePreserving, hnorm⟩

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
