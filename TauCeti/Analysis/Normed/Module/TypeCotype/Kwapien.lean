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
  exact e.tau_le.trans
    (mul_le_mul_left (mul_le_mul_right (TauCeti.TypeCotype.tau_two_two_le hν h0) _) _)

/-- An isomorphism to an inner product space bounds the cotype-two constant by its distortion
times the reciprocal scalar `L²` norm. Degenerate coefficient laws and zero spaces are allowed. -/
theorem cot_two_two_le (e : E ≃L[𝕜] H) (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0) :
    cot E ν 2 2 ≤ ‖e.symm.toContinuousLinearMap‖ₑ * (eLpNorm id 2 ν)⁻¹ *
      ‖e.toContinuousLinearMap‖ₑ := by
  exact e.cot_le.trans
    (mul_le_mul_left (mul_le_mul_right (TauCeti.TypeCotype.cot_two_two_le hν h0) _) _)

private theorem tau_ne_top_and_cot_ne_top (e : E ≃L[𝕜] H) (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) (h2 : eLpNorm id 2 ν ≠ 0) :
    tau E ν 2 2 ≠ ∞ ∧ cot E ν 2 2 ≠ ∞ := by
  constructor
  · exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hν.eLpNorm_ne_top) eNorm_ne_top)
      (e.tau_two_two_le hν h0)
  · exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top (ENNReal.inv_ne_top.mpr h2))
        eNorm_ne_top) (e.cot_two_two_le hν h0)

end ContinuousLinearEquiv

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Kwapień's theorem, with distortion bound.** A real or complex Banach space with finite
Gaussian type-two and cotype-two constants is isomorphic to a Hilbert space with distortion at
most their product. The zero space is allowed. -/
theorem exists_hilbert_equiv_of_gaussian_type_two_of_cotype_two
    {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {g : Measure 𝕜} (hg : IsStandardGaussianLaw g)
    (hτ : tau E g 2 2 ≠ ∞) (hc : cot E g 2 2 ≠ ∞) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H) (e : E ≃L[𝕜] H),
      ‖e.toContinuousLinearMap‖ₑ * ‖e.symm.toContinuousLinearMap‖ₑ ≤
        tau E g 2 2 * cot E g 2 2 := by
  have h := ContinuousLinearMap.factorsThroughHilbert_of_gaussian_type_two_of_cotype_two
    (ContinuousLinearMap.id 𝕜 E) hg hτ hc
  apply (ContinuousLinearMap.factorsThroughHilbert_id_iff _).mp
  refine h.mono ?_
  simpa only [mul_one] using
    mul_le_mul_right (ContinuousLinearMap.eNorm_id_le (𝕜 := 𝕜) (E := E))
      (tau E g 2 2 * cot E g 2 2)

/-- **Kwapień's Gaussian characterization.** The Gaussian type-two and cotype-two constants of
a real or complex Banach space are finite exactly when it is isomorphic to a Hilbert space. -/
theorem gaussian_type_two_and_cotype_two_iff_exists_hilbert_equiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {g : Measure 𝕜} (hg : IsStandardGaussianLaw g) :
    (tau E g 2 2 ≠ ∞ ∧ cot E g 2 2 ≠ ∞) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (E ≃L[𝕜] H) := by
  constructor
  · rintro ⟨hτ, hc⟩
    obtain ⟨H, _, _, _, e, _⟩ :=
      exists_hilbert_equiv_of_gaussian_type_two_of_cotype_two hg hτ hc
    exact ⟨H, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    have := hg.isProbabilityMeasure
    exact e.tau_ne_top_and_cot_ne_top (hg.memLp_id (by simp)) hg.integral_id
      (by simp [hg.eLpNorm_id_two])

private theorem gaussian_constants_ne_top_of_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ν g : Measure 𝕜} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hg : IsStandardGaussianLaw g)
    (hτ : tau E ν 2 2 ≠ ∞) (hc : cot E ν 2 2 ≠ ∞) :
    tau E g 2 2 ≠ ∞ ∧ cot E g 2 2 ≠ ∞ := by
  have := hg.isProbabilityMeasure
  constructor
  · apply ne_top_of_le_ne_top hτ
    simpa only [hg.eLpNorm_id_two, one_mul] using
      tau_le_eLpNorm_mul_tau (E := E) hg.symmetricLaw hν one_le_two
  · apply ne_top_of_le_ne_top hc
    simpa only [hg.eLpNorm_id_two, one_mul] using
      eLpNorm_mul_cot_le_cot (E := E) hg.symmetricLaw hν one_le_two

/-- **Kwapień's characterization by signs or phases.** A real or complex Banach space has type
two and cotype two for a unit probability law exactly when it is isomorphic to a Hilbert space. -/
theorem unit_type_two_and_cotype_two_iff_exists_hilbert_equiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {ν : Measure 𝕜} [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) :
    (tau E ν 2 2 ≠ ∞ ∧ cot E ν 2 2 ≠ ∞) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (E ≃L[𝕜] H) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_isStandardGaussianLaw (𝕜 := 𝕜)
    apply (gaussian_type_two_and_cotype_two_iff_exists_hilbert_equiv hg).mp
    exact gaussian_constants_ne_top_of_unit hν.ae_norm_eq_one hg h.1 h.2
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    exact e.tau_ne_top_and_cot_ne_top (hν.memLp_id 2) hν.integral_id
      (by simp [hν.eLpNorm_id two_ne_zero])

end TauCeti.TypeCotype
