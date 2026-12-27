/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.FreeLocus
public import TauCeti.Geometry.Manifold.Complex.Ball.Isometry
public import TauCeti.Geometry.Manifold.Complex.Ball.Volume
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# The invariant volume of the unit ball under `PU(1, q)`

The open unit ball `B` of `EuclideanSpace ℂ q` carries the complex hyperbolic metric of the Kähler
form `ω = -i∂∂bar log (1 - ‖x‖²)`. In Tau Ceti this Riemannian manifold is the type
`TauCeti.ComplexUnitBall`, while the group `PU(1, q)` acts on the subtype `Metric.ball 0 1`. This
file transports the Riemannian volume to the subtype. The resulting measure
`TauCeti.Matrix.ballVolume q` is `2ⁿ (1 - ‖x‖²)^(-(n + 1))` times Lebesgue measure, with `n` the
number of elements of `q`. It is invariant under `PU(1, q)`, finite on compact sets and positive on
nonempty open sets, and proper sub-balls are null sets. So the set of points of `B` fixed by an
element `γ ≠ 1` of `PU(1, q)` is a null set.

## Main definitions

* `TauCeti.Matrix.ballVolume`: the invariant volume of the ball.

## Main results

* `TauCeti.Matrix.ballVolume_eq_withDensity`: the density with respect to Lebesgue measure.
* `TauCeti.Matrix.instSMulInvariantMeasureBallVolume`: the volume is `PU(1, q)`-invariant.
* `TauCeti.Matrix.ballVolume_subBall`, `TauCeti.IsSubBall.ballVolume_eq_zero`: proper sub-balls are
  null sets.
* `TauCeti.Matrix.ballVolume_fixedBy_eq_zero`: so are the sets of fixed points.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open MeasureTheory Metric Module MulAction Set
open Matrix.GeneralLinearGroup
open scoped ENNReal Manifold

noncomputable section

namespace TauCeti

namespace Matrix

open ComplexUnitBall

variable (q : Type*) [Fintype q]

/-- **The invariant volume of the unit ball** of `EuclideanSpace ℂ q`: the Riemannian volume of the
complex hyperbolic metric of `TauCeti.ComplexUnitBall`, as a measure on the subtype
`Metric.ball 0 1`. It is `2ⁿ (1 - ‖x‖²)^(-(n + 1))` times Lebesgue measure
(`TauCeti.Matrix.ballVolume_eq_withDensity`). -/
def ballVolume : Measure (ball (0 : EuclideanSpace ℂ q) 1) :=
  (riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ q) (ComplexUnitBall (EuclideanSpace ℂ q))).map
    (homeomorphBall _)

/-- The invariant volume of the ball as the image of the Riemannian volume. -/
theorem ballVolume_def :
    ballVolume q =
      (riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ q) (ComplexUnitBall (EuclideanSpace ℂ q))).map
        (homeomorphBall _) :=
  (rfl)

/-- **The invariant volume of the ball** is `2ⁿ (1 - ‖x‖²)^(-(n + 1))` times Lebesgue measure. -/
theorem ballVolume_eq_withDensity :
    ballVolume q = ((volume : Measure (EuclideanSpace ℂ q)).comap (↑)).withDensity
      fun x : ball (0 : EuclideanSpace ℂ q) 1 ↦ ENNReal.ofReal (2 ^ Fintype.card q /
        (1 - ‖(x : EuclideanSpace ℂ q)‖ ^ 2) ^ (Fintype.card q + 1)) := by
  have he := (homeomorphBall (EuclideanSpace ℂ q)).measurableEmbedding
  have hB := MeasurableEmbedding.subtypeVal
    (isOpen_ball (x := (0 : EuclideanSpace ℂ q)) (ε := 1)).measurableSet
  ext s hs
  have himage : (homeomorphBall _) ⁻¹' s = ComplexUnitBall.coe ⁻¹' (Subtype.val '' s) := by
    ext x
    refine ⟨fun h ↦ ⟨_, h, coe_homeomorphBall x⟩, fun ⟨w, hw, h⟩ ↦ ?_⟩
    rwa [mem_preimage, show homeomorphBall _ x = w from
      Subtype.ext ((coe_homeomorphBall x).trans h.symm)]
  rw [ballVolume_def, he.map_apply, himage,
    riemannianVolume_preimage_coe (Subtype.coe_image_subset _ _), withDensity_apply _ hs,
    ← hB.setLIntegral_comap_of_subset_range (image_subset_range _ _),
    preimage_image_eq _ Subtype.val_injective]

/-- The volume of the ball is finite on compact sets. -/
instance instIsFiniteMeasureOnCompactsBallVolume : IsFiniteMeasureOnCompacts (ballVolume q) := by
  have : IsLocallyFiniteMeasure
      (riemannianVolume 𝓘(ℝ, EuclideanSpace ℂ q) (ComplexUnitBall (EuclideanSpace ℂ q))) :=
    isLocallyFiniteMeasure_riemannianVolume
  rw [ballVolume_def]
  exact Measure.IsFiniteMeasureOnCompacts.map _ (homeomorphBall _)

/-- The volume of the ball is locally finite. -/
instance instIsLocallyFiniteMeasureBallVolume : IsLocallyFiniteMeasure (ballVolume q) :=
  isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

/-- The volume of the ball is positive on nonempty open sets. -/
instance instIsOpenPosMeasureBallVolume : (ballVolume q).IsOpenPosMeasure :=
  (homeomorphBall _).continuous.isOpenPosMeasure_map (homeomorphBall _).surjective

/-- The volume of the ball is not zero. -/
instance instNeZeroBallVolume : NeZero (ballVolume q) :=
  have : Nonempty (ball (0 : EuclideanSpace ℂ q) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  ⟨Measure.measure_univ_ne_zero.1 (isOpen_univ.measure_pos _ univ_nonempty).ne'⟩

variable {q}

/-- **Proper sub-balls are null sets** for the invariant volume. -/
theorem ballVolume_subBall {W : Submodule ℂ (Fin 1 ⊕ q → ℂ)} (hW : W ≠ ⊤) :
    ballVolume q (subBall W) = 0 := by
  rcases (subBall W).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h, measure_empty]
  obtain ⟨D, rfl⟩ := exists_affineSectionSubspace_eq (mem_subBall_iff.1 hw)
  rw [ballVolume_eq_withDensity]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [(MeasurableEmbedding.subtypeVal isOpen_ball.measurableSet).comap_apply]
  let A : AffineSubspace ℝ (EuclideanSpace ℂ q) :=
    AffineSubspace.mk' (w : EuclideanSpace ℂ q) (D.restrictScalars ℝ)
  refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume A fun hA ↦ hW ?_)
  · rw [subBall_affineSectionSubspace]
    rintro _ ⟨x, hx, rfl⟩
    -- `A` is the affine subspace `w + D`, regarded as a real one
    rw [mem_preimage, SetLike.mem_coe, AffineSubspace.mem_mk'] at hx
    rwa [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.restrictScalars_mem]
  · have hD : D = ⊤ := by
      have h := congrArg AffineSubspace.direction hA
      rwa [AffineSubspace.direction_mk', AffineSubspace.direction_top,
        Submodule.restrictScalars_eq_top_iff] at h
    rw [hD, affineSectionSubspace_top]

variable [DecidableEq q]

/-- A sub-ball of dimension less than the dimension of the ball is a null set for the invariant
volume. -/
theorem _root_.TauCeti.IsSubBall.ballVolume_eq_zero {m : ℕ}
    {S : Set (ball (0 : EuclideanSpace ℂ q) 1)} (h : IsSubBall m S) (hm : m < Fintype.card q) :
    ballVolume q S = 0 := by
  obtain ⟨W, hW, rfl⟩ := h.exists_ne_top hm
  exact ballVolume_subBall hW

/-- **The volume of the ball is invariant under `PU(1, q)`.** -/
instance instSMulInvariantMeasureBallVolume :
    SMulInvariantMeasure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)
      (ball (0 : EuclideanSpace ℂ q) 1) (ballVolume q) := by
  refine ((smulInvariantMeasure_tfae _ (ballVolume q)).out 1 6).2 fun γ ↦ ?_
  induction γ using QuotientGroup.induction_on with
  | H g =>
    have h := measurePreserving_smul_riemannianVolume (I := 𝓘(ℝ, EuclideanSpace ℂ q)) g
      (ComplexUnitBall.inner_mfderiv_smul g)
    have hm := (homeomorphBall (EuclideanSpace ℂ q)).measurable
    rw [ballVolume_def, Measure.map_map (measurable_const_smul _) hm]
    conv_rhs => rw [← h.map_eq, Measure.map_map hm h.measurable]
    exact congrArg (Measure.map · _) (funext fun x ↦ (homeomorphBall_smul g x).symm)

/-- **The fixed points of an element `γ ≠ 1` of `PU(1, q)` in the ball form a null set.** -/
theorem ballVolume_fixedBy_eq_zero {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ}
    (hγ : γ ≠ 1) : ballVolume q (fixedBy (ball (0 : EuclideanSpace ℂ q) 1) γ) = 0 := by
  rcases (fixedBy (ball (0 : EuclideanSpace ℂ q) 1) γ).eq_empty_or_nonempty with h | h
  · rw [h, measure_empty]
  obtain ⟨m, hm, hS⟩ := ProjectiveIndefiniteUnitaryGroup.exists_isSubBall_fixedBy_ball hγ h
  exact hS.ballVolume_eq_zero hm

end Matrix

end TauCeti
