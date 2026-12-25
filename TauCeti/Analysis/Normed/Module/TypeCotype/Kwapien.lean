/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.HilbertFactorization
public import TauCeti.Analysis.Normed.Module.TypeCotype.Exponent.Two
public import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Analysis.Normed.Module.TypeCotype.Symmetric
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kwapień's characterization of Hilbert spaces

A real or complex Banach space is isomorphic to a Hilbert space if and only if its Gaussian
type-two and cotype-two constants are finite. The isomorphism can be chosen with distortion
at most the product of these optimal constants. Equivalently, the space has type two and
cotype two for real signs or complex phases. Both the zero space and the zero value of the
product are included.

The forward implication applies Maurey's factorization theorem to the identity and uses
`ContinuousLinearMap.factorsThroughHilbert_id_iff` to restrict the factorization to its closed
image. Conversely, an isomorphism to an inner product space bounds each second-moment constant
by its distortion times the scalar `L²` norm (or its reciprocal). These converse bounds work for
every centered law of finite second moment and do not require completeness.

## References

* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972), pp. 583–595.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorems 7.3.1–2, p. 89.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open TauCeti.TypeCotype
open scoped ENNReal NNReal

universe u

namespace ContinuousLinearEquiv

variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- An isomorphism to an inner product space bounds the type-two constant by its distortion
times the scalar `L²` norm. Completeness and nontriviality are not required. -/
theorem tau_two_two_le (e : E ≃L[𝕜] H) (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    tau E ν 2 2 ≤ ‖e.symm.toContinuousLinearMap‖ₑ * eLpNorm id 2 ν *
      ‖e.toContinuousLinearMap‖ₑ := by
  have hlo (x : E) : ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖₊ * ‖e x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, coe_nnNorm] using
      e.symm.toContinuousLinearMap.le_opNorm (e x)
  have hhi (x : E) : ‖e x‖ ≤ (‖e.toContinuousLinearMap‖₊ : ℝ) * ‖x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, coe_nnNorm] using
      e.toContinuousLinearMap.le_opNorm x
  have hH : tau H ν 2 2 ≤ eLpNorm id 2 ν := by
    rw [tau_def]
    exact iSup_le fun _ ↦ typeAt_two_two_le hν h0
  simpa only [eNorm_eq_nnNorm] using
    (e.toLinearMap.tau_le hlo hhi).trans
      (mul_le_mul_left (mul_le_mul_right hH _) _)

/-- An isomorphism to an inner product space bounds the cotype-two constant by its distortion
times the reciprocal scalar `L²` norm. Degenerate coefficient laws and zero spaces are allowed. -/
theorem cot_two_two_le (e : E ≃L[𝕜] H) (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    cot E ν 2 2 ≤ ‖e.symm.toContinuousLinearMap‖ₑ * (eLpNorm id 2 ν)⁻¹ *
      ‖e.toContinuousLinearMap‖ₑ := by
  have hlo (x : E) : ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖₊ * ‖e x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, coe_nnNorm] using
      e.symm.toContinuousLinearMap.le_opNorm (e x)
  have hhi (x : E) : ‖e x‖ ≤ (‖e.toContinuousLinearMap‖₊ : ℝ) * ‖x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, coe_nnNorm] using
      e.toContinuousLinearMap.le_opNorm x
  have hH : cot H ν 2 2 ≤ (eLpNorm id 2 ν)⁻¹ := by
    rw [cot_def]
    exact iSup_le fun _ ↦ cotypeAt_two_two_le hν h0
  simpa only [eNorm_eq_nnNorm] using
    (e.toLinearMap.cot_le hlo hhi).trans
      (mul_le_mul_left (mul_le_mul_right hH _) _)

end ContinuousLinearEquiv

namespace TauCeti.TypeCotype

/-- **Kwapień's theorem over the reals, with distortion bound.** A real Banach space with
finite Gaussian type-two and cotype-two constants is isomorphic to a Hilbert space with
distortion at most their product. The zero space is allowed. -/
theorem exists_hilbert_equiv_of_gaussian_type_two_cotype_two
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Measure ℝ} (hg : IsStandardGaussianLaw g)
    (hτ : tau E g 2 2 ≠ ∞) (hc : cot E g 2 2 ≠ ∞) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (e : E ≃L[ℝ] H),
      ‖e.toContinuousLinearMap‖ₑ * ‖e.symm.toContinuousLinearMap‖ₑ ≤
        tau E g 2 2 * cot E g 2 2 := by
  have h := ContinuousLinearMap.factorsThroughHilbert_of_gaussian_type_two_of_cotype_two
    (ContinuousLinearMap.id ℝ E) hg hτ hc
  apply (ContinuousLinearMap.factorsThroughHilbert_id_iff _).mp
  refine h.mono ?_
  simpa only [mul_one] using
    mul_le_mul_right (ContinuousLinearMap.eNorm_id_le (𝕜 := ℝ) (E := E))
      (tau E g 2 2 * cot E g 2 2)

/-- **Kwapień's theorem over the complexes, with distortion bound.** A complex Banach space
with finite type-two and cotype-two constants for normalized circular Gaussian coefficients
is isomorphic to a complex Hilbert space with distortion at most their product. -/
theorem exists_hilbert_equiv_of_complexGaussian_type_two_cotype_two
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : Measure ℂ} (hg : IsStandardGaussianLaw g)
    (hτ : tau E g 2 2 ≠ ∞) (hc : cot E g 2 2 ≠ ∞) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (e : E ≃L[ℂ] H),
      ‖e.toContinuousLinearMap‖ₑ * ‖e.symm.toContinuousLinearMap‖ₑ ≤
        tau E g 2 2 * cot E g 2 2 := by
  have h := ContinuousLinearMap.factorsThroughHilbert_of_complexGaussian_type_two_of_cotype_two
    (ContinuousLinearMap.id ℂ E) hg hτ hc
  apply (ContinuousLinearMap.factorsThroughHilbert_id_iff _).mp
  refine h.mono ?_
  simpa only [mul_one] using
    mul_le_mul_right (ContinuousLinearMap.eNorm_id_le (𝕜 := ℂ) (E := E))
      (tau E g 2 2 * cot E g 2 2)

/-- **Kwapień's characterization over the reals.** The Gaussian type-two and cotype-two
constants of a real Banach space are finite exactly when it is isomorphic to a Hilbert space. -/
theorem gaussian_type_two_cotype_two_iff_exists_hilbert_equiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Measure ℝ} (hg : IsStandardGaussianLaw g) :
    (tau E g 2 2 ≠ ∞ ∧ cot E g 2 2 ≠ ∞) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H), Nonempty (E ≃L[ℝ] H) := by
  constructor
  · rintro ⟨hτ, hc⟩
    obtain ⟨H, _, _, _, e, _⟩ :=
      exists_hilbert_equiv_of_gaussian_type_two_cotype_two hg hτ hc
    exact ⟨H, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    have := hg.isProbabilityMeasure
    have hmem : MemLp id 2 g := hg.memLp_id (by simp)
    have h2 : eLpNorm id 2 g = 1 := by
      rw [hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
      simp only [id_eq, hg.integral_norm_sq, Real.sqrt_one, ENNReal.ofReal_one]
    constructor
    · exact ne_top_of_le_ne_top (by simp [h2, ENNReal.mul_eq_top])
        (e.tau_two_two_le hmem hg.integral_id)
    · exact ne_top_of_le_ne_top (by simp [h2, ENNReal.mul_eq_top])
        (e.cot_two_two_le hmem hg.integral_id)

/-- **Kwapień's characterization over the complexes.** The type-two and cotype-two constants
for normalized circular Gaussian coefficients are finite exactly when the complex Banach space
is isomorphic to a complex Hilbert space. -/
theorem complexGaussian_type_two_cotype_two_iff_exists_hilbert_equiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : Measure ℂ} (hg : IsStandardGaussianLaw g) :
    (tau E g 2 2 ≠ ∞ ∧ cot E g 2 2 ≠ ∞) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H), Nonempty (E ≃L[ℂ] H) := by
  constructor
  · rintro ⟨hτ, hc⟩
    obtain ⟨H, _, _, _, e, _⟩ :=
      exists_hilbert_equiv_of_complexGaussian_type_two_cotype_two hg hτ hc
    exact ⟨H, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    have := hg.isProbabilityMeasure
    have hmem : MemLp id 2 g := hg.memLp_id (by simp)
    have h2 : eLpNorm id 2 g = 1 := by
      rw [hmem.eLpNorm_two_eq_ofReal_sqrt_integral]
      simp only [id_eq, hg.integral_norm_sq, Real.sqrt_one, ENNReal.ofReal_one]
    constructor
    · exact ne_top_of_le_ne_top (by simp [h2, ENNReal.mul_eq_top])
        (e.tau_two_two_le hmem hg.integral_id)
    · exact ne_top_of_le_ne_top (by simp [h2, ENNReal.mul_eq_top])
        (e.cot_two_two_le hmem hg.integral_id)

private theorem gaussian_constants_ne_top_of_unit
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ν g : Measure 𝕜} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hg : IsStandardGaussianLaw g)
    (hτ : tau E ν 2 2 ≠ ∞) (hc : cot E ν 2 2 ≠ ∞) :
    tau E g 2 2 ≠ ∞ ∧ cot E g 2 2 ≠ ∞ := by
  have := hg.isProbabilityMeasure
  have h2 : eLpNorm id 2 g = 1 := by
    rw [MemLp.eLpNorm_two_eq_ofReal_sqrt_integral (hg.memLp_id (p := 2) (by simp))]
    simp only [id_eq, hg.integral_norm_sq, Real.sqrt_one, ENNReal.ofReal_one]
  constructor
  · apply ne_top_of_le_ne_top hτ
    simpa only [h2, one_mul] using
      tau_le_eLpNorm_mul_tau (E := E) hg.symmetricLaw hν one_le_two
  · apply ne_top_of_le_ne_top hc
    simpa only [h2, one_mul] using
      eLpNorm_mul_cot_le_cot (E := E) hg.symmetricLaw hν one_le_two

/-- **Kwapień's characterization by real signs.** A real Banach space has type two and cotype
two for a unit probability law exactly when it is isomorphic to a real Hilbert space. -/
theorem unit_type_two_cotype_two_iff_exists_hilbert_equiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) :
    (tau E ν 2 2 ≠ ∞ ∧ cot E ν 2 2 ≠ ∞) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H), Nonempty (E ≃L[ℝ] H) := by
  constructor
  · intro h
    apply (gaussian_type_two_cotype_two_iff_exists_hilbert_equiv
      isStandardGaussianLaw_gaussianReal).mp
    exact gaussian_constants_ne_top_of_unit hν.ae_norm_eq_one
      isStandardGaussianLaw_gaussianReal h.1 h.2
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    constructor
    · exact ne_top_of_le_ne_top (by simp [hν.eLpNorm_id two_ne_zero, ENNReal.mul_eq_top])
        (e.tau_two_two_le (hν.memLp_id 2) hν.integral_id)
    · exact ne_top_of_le_ne_top (by simp [hν.eLpNorm_id two_ne_zero, ENNReal.mul_eq_top])
        (e.cot_two_two_le (hν.memLp_id 2) hν.integral_id)

/-- **Kwapień's characterization by complex phases.** A complex Banach space has type two
and cotype two for a unit probability law exactly when it is isomorphic to a complex Hilbert
space. -/
theorem complex_unit_type_two_cotype_two_iff_exists_hilbert_equiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ν : Measure ℂ} [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) :
    (tau E ν 2 2 ≠ ∞ ∧ cot E ν 2 2 ≠ ∞) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H), Nonempty (E ≃L[ℂ] H) := by
  constructor
  · intro h
    apply (complexGaussian_type_two_cotype_two_iff_exists_hilbert_equiv
      isStandardGaussianLaw_properComplexGaussianScalar).mp
    exact gaussian_constants_ne_top_of_unit hν.ae_norm_eq_one
      isStandardGaussianLaw_properComplexGaussianScalar h.1 h.2
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    constructor
    · exact ne_top_of_le_ne_top (by simp [hν.eLpNorm_id two_ne_zero, ENNReal.mul_eq_top])
        (e.tau_two_two_le (hν.memLp_id 2) hν.integral_id)
    · exact ne_top_of_le_ne_top (by simp [hν.eLpNorm_id two_ne_zero, ENNReal.mul_eq_top])
        (e.cot_two_two_le (hν.memLp_id 2) hν.integral_id)

end TauCeti.TypeCotype
