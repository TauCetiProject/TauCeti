/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpecialOrthogonal.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation

/-!
# Uniform measure from special orthogonal matrices

The uniform measure on the real unit sphere is invariant under special orthogonal matrices.
In dimension at least two, it is the law of a fixed unit vector rotated by a Haar-random special
orthogonal matrix, and every s-finite measure invariant under these rotations is a multiple of
the uniform measure. The orbit law lets a sphere integral be evaluated as a group integral.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9, p. 22.
-/

public section

open Matrix MeasureTheory Metric Set

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Special orthogonal matrices preserve normalized surface measure on the real unit sphere. -/
instance smulInvariantMeasure_uniformSphereMeasure_specialOrthogonal :
    SMulInvariantMeasure (Matrix.specialOrthogonalGroup ι ℝ)
      (sphere (0 : EuclideanSpace ℝ ι) 1) (uniformSphereMeasure (EuclideanSpace ℝ ι)) where
  measure_preimage_smul A s hs := by
    simpa only [matrixSpecialOrthogonalContinuousMulEquivEuclidean_smul_unitSphere] using
      SMulInvariantMeasure.measure_preimage_smul (μ := uniformSphereMeasure (EuclideanSpace ℝ ι))
        (matrixSpecialOrthogonalContinuousMulEquivEuclidean ι A :
          unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) hs

/-- The image of normalized Haar measure on the real special orthogonal group under the orbit
map at a unit vector is normalized surface measure, provided the ambient dimension is not one. -/
theorem map_smul_haarProb_specialOrthogonal (hι : Fintype.card ι ≠ 1)
    (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    (haarProb (Matrix.specialOrthogonalGroup ι ℝ)).map (· • x) =
      uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  have : Fact (Fintype.card ι ≠ 1) := ⟨hι⟩
  have : Nontrivial (EuclideanSpace ℝ ι) := ⟨⟨x, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩
  simpa only [measure_univ, one_smul] using
    (eq_measure_univ_smul_map_smul_const (haarProb (Matrix.specialOrthogonalGroup ι ℝ))
      (uniformSphereMeasure (EuclideanSpace ℝ ι)) x).symm

/-- Averaging an almost everywhere strongly measurable function at Haar-random rotations of a
fixed unit vector gives its integral with respect to normalized surface measure. -/
theorem integral_smul_haarProb_specialOrthogonal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hι : Fintype.card ι ≠ 1) (x : sphere (0 : EuclideanSpace ℝ ι) 1)
    {f : sphere (0 : EuclideanSpace ℝ ι) 1 → F}
    (hf : AEStronglyMeasurable f (uniformSphereMeasure (EuclideanSpace ℝ ι))) :
    ∫ A : Matrix.specialOrthogonalGroup ι ℝ, f (A • x) ∂haarProb _ =
      ∫ y, f y ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  have hmap := map_smul_haarProb_specialOrthogonal hι x
  rw [← hmap, integral_map (measurable_smul_const x).aemeasurable (hmap.symm ▸ hf)]

/-- In ambient dimension other than one, every s-finite measure on the real unit sphere invariant
under special orthogonal matrices is its total mass times normalized surface measure. In
particular, normalized surface measure is the unique invariant probability measure whenever the
sphere is nonempty. -/
theorem eq_measure_univ_smul_uniformSphereMeasure_specialOrthogonal (hι : Fintype.card ι ≠ 1)
    (ν : Measure (sphere (0 : EuclideanSpace ℝ ι) 1)) [SFinite ν]
    [SMulInvariantMeasure (Matrix.specialOrthogonalGroup ι ℝ) _ ν] :
    ν = ν univ • uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  rcases isEmpty_or_nonempty (sphere (0 : EuclideanSpace ℝ ι) 1) with hS | ⟨⟨x⟩⟩
  · simp [Measure.eq_zero_of_isEmpty ν]
  have : Fact (Fintype.card ι ≠ 1) := ⟨hι⟩
  rw [← map_smul_haarProb_specialOrthogonal hι x]
  exact eq_measure_univ_smul_map_smul_const _ ν x

end TauCeti.Probability
