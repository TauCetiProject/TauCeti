/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Products of standard Gaussian vectors

Grouping independent standard Gaussian scalars by their first index produces independent
standard Gaussian vectors. Likewise, transposing a finite family of independent standard Gaussian
vectors produces independent standard Gaussian columns, and applying a linear isometry equivalence
column by column preserves the product standard Gaussian law.

## Main results

* `TauCeti.Probability.map_pi_gaussianReal_to_vectors`: the grouped product law.
* `TauCeti.Probability.measurePreserving_transpose_pi_stdGaussian`: transposing a finite array of
  independent standard Gaussian vectors preserves the product standard Gaussian law.
* `TauCeti.Probability.measurePreserving_linearIsometryEquiv_pi_stdGaussian`: applying a linear
  isometry equivalence column by column preserves the product standard Gaussian law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- Grouping a product of standard Gaussian scalars into vectors gives a product of
standard multivariate Gaussian laws. -/
theorem map_pi_gaussianReal_to_vectors {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] :
    (Measure.pi fun _ : ι × κ ↦ gaussianReal 0 1).map
        (fun z j ↦ WithLp.toLp 2 fun i : κ ↦ z (j, i)) =
      Measure.pi fun _ : ι ↦ multivariateGaussian 0 (1 : Matrix κ κ ℝ) := by
  classical
  let fiber (j : ι) := {p : ι × κ // p.1 = j}
  let e (j : ι) : κ ≃ fiber j :=
    { toFun := fun i ↦ ⟨(j, i), rfl⟩
      invFun := fun p ↦ p.val.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        apply Subtype.ext
        exact Prod.ext p.property.symm rfl }
  have hfiber (j : ι) :
      MeasurePreserving
        (fun z : fiber j → ℝ ↦ WithLp.toLp 2 fun i : κ ↦ z (e j i))
        (Measure.pi fun _ : fiber j ↦ gaussianReal 0 1)
        (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) := by
    refine ⟨(WithLp.measurable_toLp 2 _).comp
      (MeasurableEquiv.piCongrLeft (fun _ : fiber j ↦ ℝ) (e j)).symm.measurable, ?_⟩
    calc
      Measure.map (fun z : fiber j → ℝ ↦ WithLp.toLp 2 fun i : κ ↦ z (e j i))
          (Measure.pi fun _ : fiber j ↦ gaussianReal 0 1) =
        Measure.map (WithLp.toLp 2 ∘
          (MeasurableEquiv.piCongrLeft (fun _ : fiber j ↦ ℝ) (e j)).symm)
          (Measure.pi fun _ : fiber j ↦ gaussianReal 0 1) := by
            congr 1
      _ = Measure.map (WithLp.toLp 2)
          (Measure.map
            (MeasurableEquiv.piCongrLeft (fun _ : fiber j ↦ ℝ) (e j)).symm
            (Measure.pi fun _ : fiber j ↦ gaussianReal 0 1)) := by
              rw [← Measure.map_map (WithLp.measurable_toLp 2 _)
                (MeasurableEquiv.piCongrLeft (fun _ : fiber j ↦ ℝ) (e j)).symm.measurable]
      _ = Measure.map (WithLp.toLp 2)
          (Measure.pi fun _ : κ ↦ gaussianReal 0 1) := by
            rw [(measurePreserving_piCongrLeft
              (fun _ : fiber j ↦ gaussianReal 0 1) (e j)).symm.map_eq]
      _ = multivariateGaussian 0 (1 : Matrix κ κ ℝ) :=
        (multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ κ)).symm
  have hregroup := measurePreserving_pi_fiberwise
    (f := fun p : ι × κ ↦ p.1)
    (μ := fun _ : ι × κ ↦ gaussianReal 0 1)
    (ν := fun _ : ι ↦ multivariateGaussian 0 (1 : Matrix κ κ ℝ))
    (g := fun j z ↦ WithLp.toLp 2 fun i : κ ↦ z (e j i))
    hfiber
  convert hregroup.map_eq using 1

/-- Transposing a finite family of independent standard Gaussian vectors in `EuclideanSpace ℝ κ`
produces an independent family of standard Gaussian columns in `EuclideanSpace ℝ ι`. -/
theorem measurePreserving_transpose_pi_stdGaussian {ι κ : Type*} [Fintype ι] [Fintype κ] :
    MeasurePreserving
      (fun (z : ι → EuclideanSpace ℝ κ) (a : κ) ↦ WithLp.toLp 2 fun i ↦ z i a)
      (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ κ))
      (Measure.pi fun _ : κ ↦ stdGaussian (EuclideanSpace ℝ ι)) :=
  (measurePreserving_pi _ _ fun _ : κ ↦ measurePreserving_toLp_pi_gaussianReal).comp <|
    (measurePreserving_flip fun (_ : ι) (_ : κ) ↦ gaussianReal 0 1).comp
      (measurePreserving_pi _ _ fun _ : ι ↦ measurePreserving_ofLp_stdGaussian)

/-- Applying a linear isometry equivalence column by column to a finite family of independent
standard Gaussian vectors produces an independent family of standard Gaussian vectors. -/
theorem measurePreserving_linearIsometryEquiv_pi_stdGaussian {ι ι' κ : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι') :
    MeasurePreserving
      (fun (z : ι → EuclideanSpace ℝ κ) (k : ι') ↦
        WithLp.toLp 2 fun a : κ ↦ U (WithLp.toLp 2 fun i ↦ z i a) k)
      (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ κ))
      (Measure.pi fun _ : ι' ↦ stdGaussian (EuclideanSpace ℝ κ)) :=
  measurePreserving_transpose_pi_stdGaussian.comp <|
    (measurePreserving_pi _ _ fun _ : κ ↦ U.measurePreserving_stdGaussian).comp
      measurePreserving_transpose_pi_stdGaussian

end TauCeti.Probability
