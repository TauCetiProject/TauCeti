/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.Geometry.Manifold.Orientation.Sum

/-!
# The signed fundamental class of a zero-dimensional point manifold

The homological orientation constructed from a smooth orientation of a point has fundamental
class equal to its signed actual singular point class. The examples include both orientations of
`Fin 0 → ℝ` and opposite local signs on the disjoint sum of two copies of that native manifold.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set Topology
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {M E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [Subsingleton M] [ChartedSpace H M] [IsManifold I 1 M]
  [ChartedSpace E M]

open Classical in
/-- On an actual point manifold, the fundamental class of a smooth rank-zero orientation is
its positive or negative singular point class, with the sign of the given tangent orientation. -/
theorem fundamentalClass_toHomologicalOrientationOfZeroDim_of_subsingleton
    (o : Manifold.Orientation I M (Fin 0)) (x : M) :
    o.toHomologicalOrientationOfZeroDim.fundamentalClass
        (o.finrank_eq_zero) =
      if o.orientationAt x = positiveOrientation then
        singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x 1
      else -(singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x 1) := by
  classical
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hpt : singularHomologyToLocalHomology R x 0
      (singularHomology₀Section R (X := TopCat.of M) x 1) = localHomologyPointClass R {x} x 1 :=
    singularHomologyToLocalHomology_singularHomology₀Section R x x 1
  symm
  apply HomologicalOrientation.eq_fundamentalClass
  intro y
  have hy : y = x := Subsingleton.elim _ _
  subst y
  rw [toHomologicalOrientationOfZeroDim_apply, localOrientationOfZeroDim_coe]
  dsimp only [R] at hpt
  split_ifs
  · exact hpt
  · exact ((singularHomologyToLocalHomology R x 0).map_neg _).trans
      (congrArg Neg.neg hpt)

end TauCeti.Manifold.Orientation

namespace TauCeti

/-! ### Native point and disconnected checks -/

private abbrev PointModel := Fin 0 → ℝ

private def positivePointOrientation : Manifold.Orientation 𝓘(ℝ, PointModel) PointModel (Fin 0) :=
  Manifold.Orientation.model positiveOrientation (by simp [PointModel])

private theorem orientationAt_positivePointOrientation :
    positivePointOrientation.orientationAt (0 : PointModel) = positiveOrientation :=
  Manifold.Orientation.orientationAt_model (I := 𝓘(ℝ, PointModel))
    positiveOrientation (by simp [PointModel]) 0

/-- The positively oriented point gives its actual absolute singular point generator. -/
private theorem point_fundamentalClass_positive :
    positivePointOrientation.toHomologicalOrientationOfZeroDim.fundamentalClass
        (by simp [PointModel]) =
      singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
        (X := TopCat.of PointModel) (0 : PointModel) 1 := by
  have hp := orientationAt_positivePointOrientation
  simpa only [hp, ↓reduceIte] using
    Manifold.Orientation.fundamentalClass_toHomologicalOrientationOfZeroDim_of_subsingleton
      positivePointOrientation (0 : PointModel)

/-- Reversing the actual smooth point orientation gives the negative singular point generator. -/
example : (-positivePointOrientation).toHomologicalOrientationOfZeroDim.fundamentalClass
      (by simp [PointModel]) =
    -(singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
      (X := TopCat.of PointModel) (0 : PointModel) 1) := by
  rw [Manifold.Orientation.toHomologicalOrientationOfZeroDim_neg,
    HomologicalOrientation.fundamentalClass_neg]
  exact congrArg Neg.neg point_fundamentalClass_positive

/-- The native two-point manifold has an actual smooth orientation whose two components give
opposite signed local point generators. -/
example : ∃ o : Manifold.Orientation 𝓘(ℝ, PointModel) (PointModel ⊕ PointModel) (Fin 0),
    (o.toHomologicalOrientationOfZeroDim (.inl 0)).val =
        localHomologyPointClass (M := PointModel ⊕ PointModel)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) {(.inl 0)} (.inl 0) 1 ∧
      (o.toHomologicalOrientationOfZeroDim (.inr 0)).val =
        -(localHomologyPointClass (M := PointModel ⊕ PointModel)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) {(.inr 0)} (.inr 0) 1) := by
  refine ⟨positivePointOrientation.sum (-positivePointOrientation), ?_, ?_⟩ <;>
    rw [Manifold.Orientation.toHomologicalOrientationOfZeroDim_apply,
      Manifold.Orientation.localOrientationOfZeroDim_coe]
  · exact ite_eq_left ((Manifold.Orientation.orientationAt_sum_inl _ _ _).trans
      orientationAt_positivePointOrientation)
  · have h := (Manifold.Orientation.orientationAt_sum_inr positivePointOrientation
      (-positivePointOrientation) 0).trans ((Manifold.Orientation.orientationAt_neg _ _).trans
        (congrArg Neg.neg orientationAt_positivePointOrientation))
    exact ite_eq_right (h.trans_ne (Module.Ray.ne_neg_self _).symm)

end TauCeti
