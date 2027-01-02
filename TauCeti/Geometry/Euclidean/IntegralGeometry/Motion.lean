/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.Rotation
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.Topology.Algebra.Group.Shear
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The invariant measure on rigid motions

A rigid motion of `ℝ^d = EuclideanSpace ℝ (Fin d)` is a map `x ↦ ϑ x + t` with `ϑ` in the
orthogonal group `O(d) = Matrix.orthogonalGroup (Fin d) ℝ` and `t` a vector. The motions are
parametrized by the pairs `(ϑ, t)`, and the **motion measure** `TauCeti.motionMeasure d` is the
product of the rotation probability `TauCeti.rotationMeasure d` and Lebesgue measure. In these
parameters the composite of `(ϑ, t)` with a fixed motion `(η, s)` is `(η ϑ, η t + s)` on the left
and `(ϑ η, ϑ s + t)` on the right, and the inverse of `(ϑ, t)` is `(ϑ⁻¹, -ϑ⁻¹ t)`; the motion
measure is invariant under all three maps. The motions that carry a given point into a set `A`
have motion measure `volume A`.

## Main definitions

* `TauCeti.motion`: the rigid motion `x ↦ ϑ x + t`.
* `TauCeti.motionMeasure`: the invariant measure on rigid motions, in the parameters `(ϑ, t)`.

## Main results

* `TauCeti.motion_motion`, `TauCeti.motion_inv_neg_motion`: composition and inversion of motions
  in the parameters.
* `AffineIsometryEquiv.motion_ofLinearIsometryEquiv`: every affine isometry of `ℝ^d` is a
  rigid motion.
* `TauCeti.measurePreserving_motionMeasure_mul_left`,
  `TauCeti.measurePreserving_motionMeasure_mul_right`,
  `TauCeti.measurePreserving_motionMeasure_inv`: invariance of the motion measure under
  composition with a fixed motion on either side and under inversion.
* `TauCeti.motionMeasure_setOf_motion_mem`: the motions that carry `x` into `A` have measure
  `volume A`, for every set `A`.
* `TauCeti.motionMeasure_spec`: the three invariances, and the value `ω_d` for the unit ball.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 13.2.10,
  p. 586, and (13.8), p. 587.
-/

public section

noncomputable section

open MeasureTheory Metric Set Function
open Matrix.UnitaryGroup (toLinearIsometryEquiv)

namespace TauCeti

variable {d : ℕ}

/-- The **rigid motion** `x ↦ ϑ x + t` of `ℝ^d`, for an orthogonal matrix `ϑ` and a vector
`t`. -/
def motion (g : Matrix.orthogonalGroup (Fin d) ℝ) (t x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  toLinearIsometryEquiv g x + t

/-- The rigid motion with parameters `(ϑ, t)` is `x ↦ ϑ x + t`. -/
theorem motion_def (g : Matrix.orthogonalGroup (Fin d) ℝ) (t x : EuclideanSpace ℝ (Fin d)) :
    motion g t x = toLinearIsometryEquiv g x + t :=
  (rfl)

/-- The motion with parameters `(1, t)` is the translation by `t`. -/
@[simp]
theorem motion_one (t x : EuclideanSpace ℝ (Fin d)) : motion 1 t x = x + t := by
  rw [motion_def, map_one, LinearIsometryEquiv.coe_one, id_eq]

/-- The motion with parameters `(ϑ, 0)` is the rotation `ϑ`. -/
@[simp]
theorem motion_zero (g : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    motion g 0 x = toLinearIsometryEquiv g x := by
  rw [motion_def, add_zero]

/-- Composition of rigid motions in the parameters: `(η, s) ∘ (ϑ, t) = (η ϑ, η t + s)`. -/
theorem motion_motion (h g : Matrix.orthogonalGroup (Fin d) ℝ)
    (s t x : EuclideanSpace ℝ (Fin d)) :
    motion h s (motion g t x) = motion (h * g) (toLinearIsometryEquiv h t + s) x := by
  rw [motion_def, motion_def, motion_def, map_add,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, add_assoc]

/-- Inversion of rigid motions in the parameters: the motion `(ϑ⁻¹, -ϑ⁻¹ t)` undoes
`(ϑ, t)`. -/
@[simp]
theorem motion_inv_neg_motion (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (t x : EuclideanSpace ℝ (Fin d)) :
    motion g⁻¹ (-(toLinearIsometryEquiv g).symm t) (motion g t x) = x := by
  rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply, motion_motion, inv_mul_cancel,
    motion_one, add_neg_cancel, add_zero]

/-- A rigid motion is an isometry. -/
theorem isometry_motion (g : Matrix.orthogonalGroup (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    Isometry (motion g t) :=
  (isometry_add_right t).comp (toLinearIsometryEquiv g).isometry

/-- A rigid motion is a rotation followed by a translation. -/
theorem image_motion_eq (M : Set (EuclideanSpace ℝ (Fin d)))
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    motion g t '' M = (· + t) '' (toLinearIsometryEquiv g '' M) := by
  simp only [image_image, motion_def]

/-- The image of a measurable set under a rigid motion is measurable. -/
theorem _root_.MeasurableSet.image_motion {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : MeasurableSet M)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (motion g t '' M) := by
  rw [image_motion_eq]
  exact (measurableEmbedding_addRight t).measurableSet_image.2
    ((toLinearIsometryEquiv g).toHomeomorph.measurableEmbedding.measurableSet_image.2 hM)

/-- A rigid motion does not change the volume of a set. -/
@[simp]
theorem volume_image_motion (M : Set (EuclideanSpace ℝ (Fin d)))
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    volume (motion g t '' M) = volume M := by
  rw [image_motion_eq, image_add_right, measure_preimage_add_right]
  exact (toLinearIsometryEquiv g).toAffineIsometryEquiv.addHaar_image volume M

/-- The rigid motion `ϑ x + t` is jointly continuous in `ϑ`, `t` and `x`. -/
theorem continuous_motion :
    Continuous fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ motion p.1 p.2.1 p.2.2 := by
  have hclm : Continuous fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ ((toLinearIsometryEquiv p.1).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp continuous_fst
  have hrot : Continuous fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ toLinearIsometryEquiv p.1 p.2.2 :=
    hclm.clm_apply (continuous_snd.comp continuous_snd)
  simp only [motion_def]
  exact hrot.add (continuous_fst.comp continuous_snd)

/-- The rigid motion `ϑ x + t` is jointly measurable in `ϑ`, `t` and `x`. -/
theorem measurable_motion :
    Measurable fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ motion p.1 p.2.1 p.2.2 :=
  continuous_motion.measurable

/-- The **invariant measure on rigid motions**, in the parameters `(ϑ, t)` of the motion
`x ↦ ϑ x + t`: the product of the rotation probability on `O(d)` and Lebesgue measure on
`ℝ^d`. -/
def motionMeasure (d : ℕ) :
    Measure (Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) :=
  (rotationMeasure d).prod volume

/-- The motion measure is the product of the rotation probability and Lebesgue measure. -/
theorem motionMeasure_def (d : ℕ) : motionMeasure d = (rotationMeasure d).prod volume :=
  (rfl)

instance instSigmaFiniteMotionMeasure (d : ℕ) : SigmaFinite (motionMeasure d) := by
  rw [motionMeasure_def]
  infer_instance

/-- The motion measure of a product set is the product of the measures of its factors. -/
@[simp]
theorem motionMeasure_prod (S : Set (Matrix.orthogonalGroup (Fin d) ℝ))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    motionMeasure d (S ×ˢ A) = rotationMeasure d S * volume A := by
  rw [motionMeasure_def, Measure.prod_prod]

/-- The motion measure is invariant under composition with a fixed motion `(η, s)` on the left,
which is `(ϑ, t) ↦ (η ϑ, η t + s)` in the parameters. -/
theorem measurePreserving_motionMeasure_mul_left (h : Matrix.orthogonalGroup (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (h * p.1, toLinearIsometryEquiv h p.2 + s)) (motionMeasure d) (motionMeasure d) :=
  (measurePreserving_mul_left (rotationMeasure d) h).prod
    ((measurePreserving_add_right volume s).comp (toLinearIsometryEquiv h).measurePreserving)

/-- The motion measure is invariant under composition with a fixed motion `(η, s)` on the right,
which is `(ϑ, t) ↦ (ϑ η, ϑ s + t)` in the parameters. -/
theorem measurePreserving_motionMeasure_mul_right (h : Matrix.orthogonalGroup (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (p.1 * h, toLinearIsometryEquiv p.1 s + p.2)) (motionMeasure d) (motionMeasure d) := by
  have hm : Measurable (uncurry fun (g : Matrix.orthogonalGroup (Fin d) ℝ)
      (t : EuclideanSpace ℝ (Fin d)) ↦ toLinearIsometryEquiv g s + t) :=
    measurable_motion.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact (measurePreserving_mul_right (rotationMeasure d) h).skew_product hm
    (ae_of_all _ fun _ ↦ (measurePreserving_add_left volume _).map_eq)

/-- The motion measure is invariant under inversion of motions, which is
`(ϑ, t) ↦ (ϑ⁻¹, -ϑ⁻¹ t)` in the parameters. -/
theorem measurePreserving_motionMeasure_inv :
    MeasurePreserving (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (p.1⁻¹, -toLinearIsometryEquiv p.1⁻¹ p.2)) (motionMeasure d) (motionMeasure d) := by
  have hm : Measurable (uncurry fun (g : Matrix.orthogonalGroup (Fin d) ℝ)
      (t : EuclideanSpace ℝ (Fin d)) ↦ -toLinearIsometryEquiv g⁻¹ t) := by
    have h := (measurable_motion (d := d)).comp
      (f := fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1⁻¹, 0, p.2))
      ((measurable_inv.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
    simp only [Function.comp_def, motion_zero] at h
    exact h.neg
  exact (Measure.measurePreserving_inv (rotationMeasure d)).skew_product hm
    (ae_of_all _ fun g ↦ ((Measure.measurePreserving_neg volume).comp
      (toLinearIsometryEquiv g⁻¹).measurePreserving).map_eq)

/-- The second component of the shear `(ϑ, t) ↦ (ϑ, ϑ x + t)` is jointly measurable. -/
private theorem measurable_uncurry_motion (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (uncurry fun (g : Matrix.orthogonalGroup (Fin d) ℝ)
      (t : EuclideanSpace ℝ (Fin d)) ↦ motion g t x) :=
  measurable_motion.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

/-- The shear `(ϑ, t) ↦ (ϑ, ϑ x + t)` of the parameter space of the motions, as a measurable
equivalence: its second component is the image of `x` under the motion, and its inverse is the
shear of `-x`. -/
private def motionShear (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ≃ᵐ
      Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) :=
  (prodVAddHomeomorph (fun g ↦ toLinearIsometryEquiv g x)
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_apply x)).toMeasurableEquiv

private theorem motionShear_apply (x : EuclideanSpace ℝ (Fin d))
    (p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) :
    motionShear x p = (p.1, motion p.1 p.2 x) := by
  simp only [motionShear, Homeomorph.toMeasurableEquiv_coe, prodVAddHomeomorph_apply,
    vadd_eq_add, motion_def]

private theorem measurePreserving_motionShear (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (motionShear x) (motionMeasure d) (motionMeasure d) := by
  rw [motionMeasure_def]
  convert (MeasurePreserving.id (rotationMeasure d)).skew_product (measurable_uncurry_motion x)
    (ae_of_all _ fun _ ↦ (measurePreserving_add_left volume _).map_eq)
    using 1
  exact funext (motionShear_apply x)

/-- The motions that carry a point `x` into a set `A` have motion measure `volume A`. No
measurability of `A` is needed. -/
@[simp]
theorem motionMeasure_setOf_motion_mem (x : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    motionMeasure d {p | motion p.1 p.2 x ∈ A} = volume A := by
  have hpre : {p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) |
      motion p.1 p.2 x ∈ A} = motionShear x ⁻¹' (univ ×ˢ A) := by
    ext p
    rw [mem_preimage, motionShear_apply, mem_prod, mem_ofPred_eq, and_iff_right (mem_univ _)]
  rw [hpre, (measurePreserving_motionShear x).measure_preimage_equiv, motionMeasure_prod,
    measure_univ, one_mul]

/-- **The motion measure.** `motionMeasure d` is invariant under composition with a fixed motion
on the left and on the right and under inversion, and the motions that carry a given point into
the closed unit ball have measure `ω_d`, the volume of the unit ball of `ℝ^d`. -/
theorem motionMeasure_spec (h : Matrix.orthogonalGroup (Fin d) ℝ)
    (s x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        (h * p.1, toLinearIsometryEquiv h p.2 + s)) (motionMeasure d) (motionMeasure d) ∧
      MeasurePreserving (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        (p.1 * h, toLinearIsometryEquiv p.1 s + p.2)) (motionMeasure d) (motionMeasure d) ∧
      MeasurePreserving (fun p : Matrix.orthogonalGroup (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        (p.1⁻¹, -toLinearIsometryEquiv p.1⁻¹ p.2)) (motionMeasure d) (motionMeasure d) ∧
      motionMeasure d {p | motion p.1 p.2 x ∈ closedBall 0 1} = unitBallVolume d := by
  refine ⟨measurePreserving_motionMeasure_mul_left h s,
    measurePreserving_motionMeasure_mul_right h s, measurePreserving_motionMeasure_inv, ?_⟩
  rw [motionMeasure_setOf_motion_mem, volume_closedBall_eq_unitBallVolume_mul _ zero_le_one,
    ENNReal.ofReal_one, one_pow, mul_one, finrank_euclideanSpace_fin]

/-- Every affine isometry `f` of `ℝ^d` is a rigid motion: its rotation is the orthogonal matrix
of the linear part of `f`, and its translation is `f 0`. -/
theorem _root_.AffineIsometryEquiv.motion_ofLinearIsometryEquiv
    (f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    motion (Matrix.UnitaryGroup.ofLinearIsometryEquiv f.linearIsometryEquiv) (f 0) = f := by
  ext1 x
  rw [motion_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv, ← vadd_eq_add,
    ← f.map_vadd, vadd_eq_add, add_zero]

end TauCeti
