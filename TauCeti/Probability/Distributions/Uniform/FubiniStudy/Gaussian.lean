/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.Uniform.FubiniStudy.Basic

/-!
# The Fubini–Study measure as the law of the line of a Gaussian vector

The complex line spanned by a random vector of `ℂⁿ⁺¹` has law the Fubini–Study measure whenever the
law of the vector is unitarily invariant and does not charge the origin
(`TauCeti.ComplexProjectiveSpace.map_ofVector_eq_fubiniStudyMeasure`): the law of the line is then
an invariant probability measure on `CPⁿ`, and there is only one. This applies to a vector of
independent standard complex Gaussian coordinates, which is the usual way to sample a random pure
quantum state.

## Main results

* `TauCeti.ComplexProjectiveSpace.map_ofVector_eq_fubiniStudyMeasure`: the line of a unitarily
  invariant random vector.
* `TauCeti.ComplexProjectiveSpace.map_ofVector_properComplexGaussianMeasure`: the line of a vector
  of independent standard complex Gaussian coordinates.
* `TauCeti.ComplexProjectiveSpace.map_ofVector_stdGaussian`: the line of a standard Gaussian vector
  of the real inner product space underlying `ℂⁿ⁺¹`.

## References

* K. Życzkowski and H.-J. Sommers, *Induced measures in the space of mixed quantum states*,
  J. Phys. A 34 (2001), 7111–7125, §II.A and Appendix A.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped ComplexOrder

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- **The line of a unitarily invariant random vector has law the Fubini–Study measure**, provided
the vector is nonzero almost surely. -/
theorem map_ofVector_eq_fubiniStudyMeasure (μ : Measure (EuclideanSpace ℂ (Fin (n + 1))))
    [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (hμ : ∀ A : unitaryGroup (Fin (n + 1)) ℂ, μ.map (UnitaryGroup.toLinearIsometryEquiv A) = μ) :
    μ.map (ofVector n) = fubiniStudyMeasure n := by
  have : IsProbabilityMeasure (μ.map (ofVector n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_ofVector n).aemeasurable).2 inferInstance
  -- The law of the line is invariant, because the ray map is equivariant off the origin.
  have : SMulInvariantMeasure (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n)
      (μ.map (ofVector n)) := by
    refine ⟨fun A s hs ↦ ?_⟩
    have hA : Measurable (UnitaryGroup.toLinearIsometryEquiv A) :=
      (UnitaryGroup.toLinearIsometryEquiv A).continuous.measurable
    have hne : ∀ᵐ v ∂μ, v ≠ 0 := compl_mem_ae_iff.2 h0
    have hae : (A • ·) ∘ ofVector n =ᵐ[μ] ofVector n ∘ UnitaryGroup.toLinearIsometryEquiv A :=
      hne.mono fun v hv ↦ (ofVector_toLinearIsometryEquiv A hv).symm
    rw [← Measure.map_apply (measurable_const_smul A) hs,
      Measure.map_map (measurable_const_smul A) (measurable_ofVector n), Measure.map_congr hae,
      ← Measure.map_map (measurable_ofVector n) hA, hμ]
  exact eq_fubiniStudyMeasure _

/-- **The line of a vector of independent standard complex Gaussian coordinates has law the
Fubini–Study measure.** The Gaussian law is unitarily invariant because its covariance is the
identity, and it does not charge the origin because it has a density. -/
theorem map_ofVector_properComplexGaussianMeasure :
    ((properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ) 1).map (WithLp.toLp 2)).map (ofVector n) =
      fubiniStudyMeasure n := by
  have hL : Measurable (WithLp.toLp 2 : (Fin (n + 1) → ℂ) → EuclideanSpace ℂ (Fin (n + 1))) := by
    fun_prop
  have : IsProbabilityMeasure ((properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ) 1).map
      (WithLp.toLp 2 : _ → EuclideanSpace ℂ (Fin (n + 1)))) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  refine map_ofVector_eq_fubiniStudyMeasure _ ?_ fun A ↦ ?_
  · have h0 : (WithLp.toLp 2 : _ → EuclideanSpace ℂ (Fin (n + 1))) ⁻¹' {0} = {0} := by
      ext z
      simp
    rw [Measure.map_apply hL (measurableSet_singleton 0), h0,
      properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one]
    exact measure_singleton 0
  · have hA : Measurable (UnitaryGroup.toLinearIsometryEquiv A) :=
      (UnitaryGroup.toLinearIsometryEquiv A).continuous.measurable
    -- In coordinates `A` acts by `z ↦ A z`, which carries covariance `1` to `A * 1 * Aᴴ = 1`.
    have hcomm : UnitaryGroup.toLinearIsometryEquiv A ∘ WithLp.toLp 2 =
        WithLp.toLp 2 ∘ fun z ↦ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ z + 0 := by
      ext z i
      rw [Function.comp_apply, UnitaryGroup.toLinearIsometryEquiv_apply, Function.comp_apply,
        add_zero]
    have hcov : (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) * 1 * (A : Matrix _ _ ℂ)ᴴ = 1 := by
      rw [mul_one]
      exact Matrix.mem_unitaryGroup_iff.1 A.property
    rw [Measure.map_map hA hL, hcomm, ← Measure.map_map hL (by fun_prop),
      map_affine_properComplexGaussianMeasure _ Matrix.PosSemidef.one, hcov, mulVec_zero, add_zero]

/-- **The line of a standard Gaussian vector of `ℂⁿ⁺¹`, as a real inner product space, has law the
Fubini–Study measure**: the direction of such a vector is uniform on the sphere. -/
theorem map_ofVector_stdGaussian :
    (stdGaussian (EuclideanSpace ℂ (Fin (n + 1)))).map (ofVector n) = fubiniStudyMeasure n := by
  rw [funext (ofVector_eq_mk_sphereDirection n), ← Function.comp_def (mk n),
    ← Measure.map_map (measurable_mk n) (measurable_sphereDirection _),
    stdGaussian_map_sphereDirection, map_mk_uniformSphereMeasure]

end TauCeti.ComplexProjectiveSpace
