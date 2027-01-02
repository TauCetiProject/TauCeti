/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
public import TauCeti.Probability.Distributions.Uniform.FubiniStudy.Basic

/-!
# The Fubini–Study measure as the law of the line of a Gaussian vector

The complex line spanned by a vector of independent standard complex Gaussian coordinates has law
the Fubini–Study measure. This is the usual way to sample a random pure quantum state. The law of
such a vector is unitarily invariant and does not charge the origin, so this is a case of
`TauCeti.ComplexProjectiveSpace.map_ofVector_eq_fubiniStudyMeasure`.

## Main results

* `TauCeti.ComplexProjectiveSpace.map_ofVector_properComplexGaussianMeasure`: the line of a vector
  of independent standard complex Gaussian coordinates.
* `TauCeti.ComplexProjectiveSpace.map_ofVector_stdGaussian`: the line of a standard Gaussian vector
  of the real inner product space underlying `ℂⁿ⁺¹`.

## References

* K. Zyczkowski and H.-J. Sommers, *Induced measures in the space of mixed quantum states*,
  J. Phys. A 34 (2001), 7111–7125, §II.A and Appendix A.
-/

public section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped ComplexOrder

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- **The line of a vector of independent standard complex Gaussian coordinates has law the
Fubini–Study measure.** -/
@[simp]
theorem map_ofVector_properComplexGaussianMeasure :
    ((properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ) 1).map (WithLp.toLp 2)).map (ofVector n) =
      fubiniStudyMeasure n := by
  have hL : Measurable (WithLp.toLp 2 : (Fin (n + 1) → ℂ) → EuclideanSpace ℂ (Fin (n + 1))) := by
    fun_prop
  refine map_ofVector_eq_fubiniStudyMeasure _ ?_ fun A ↦ ?_
  · -- The Gaussian law does not charge the origin, because it has a density.
    have h0 : (WithLp.toLp 2 : _ → EuclideanSpace ℂ (Fin (n + 1))) ⁻¹' {0} = {0} := by
      ext z
      simp
    rw [Measure.map_apply hL (measurableSet_singleton 0), h0,
      properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one]
    exact measure_singleton 0
  · have hA : Measurable (UnitaryGroup.toLinearIsometryEquiv A) :=
      (UnitaryGroup.toLinearIsometryEquiv A).continuous.measurable
    -- The Gaussian law is unitarily invariant: in coordinates `A` acts by `z ↦ A z`, and its rows
    -- are orthonormal, that is `A * Aᴴ = 1`.
    have hcomm : UnitaryGroup.toLinearIsometryEquiv A ∘ WithLp.toLp 2 =
        WithLp.toLp 2 ∘ fun z ↦ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ z := by
      ext z i
      rw [Function.comp_apply, UnitaryGroup.toLinearIsometryEquiv_apply, Function.comp_apply]
    rw [Measure.map_map hA hL, hcomm, ← Measure.map_map hL (by fun_prop),
      properComplexGaussianMeasure_zero_one_eq_pi,
      map_mulVec_pi_properComplexGaussianScalar_of_mul_conjTranspose_eq_one _
        (Matrix.mem_unitaryGroup_iff.1 A.property)]

/-- **The line of a standard Gaussian vector of `ℂⁿ⁺¹`, as a real inner product space, has law the
Fubini–Study measure.** -/
@[simp]
theorem map_ofVector_stdGaussian :
    (stdGaussian (EuclideanSpace ℂ (Fin (n + 1)))).map (ofVector n) = fubiniStudyMeasure n := by
  -- The direction of a standard Gaussian vector is uniform on the sphere.
  rw [funext (ofVector_eq_mk_sphereDirection n), ← Function.comp_def (mk n),
    ← Measure.map_map (measurable_mk n) (measurable_sphereDirection _),
    stdGaussian_map_sphereDirection, map_mk_uniformSphereMeasure]

end TauCeti.ComplexProjectiveSpace
