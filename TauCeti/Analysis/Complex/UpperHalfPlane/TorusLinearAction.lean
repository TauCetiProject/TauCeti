/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.LinearAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.MarkedTorus
public import TauCeti.Geometry.Manifold.Complex.Orientation
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.Complex.Orientation.Determinant
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The integral linear action on complex tori

For any full discrete lattice in `ℂ`, the orientation sign of the real linear action on its
quotient is the determinant of the integral matrix. In the normalized torus of `τ : ℍ`, the
ordered periods `(1, τ)` give the basis for the lift and for its action on first homology.

## Main declarations

* `Module.Basis.orientationSign_torusLinearDiffeomorphHom` computes the local sign for the
  canonical complex orientation.
* `UpperHalfPlane.torusLinearLift` and `UpperHalfPlane.torusLinearDiffeomorphHom` specialize the
  action to the normalized torus and its ordered periods.
* `UpperHalfPlane.singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass` identifies the
  action on each marked first homology class with the corresponding matrix column.
* `UpperHalfPlane.exists_diffeomorph_complexTorus_singularHomologyMap_eq` realizes every first
  homology automorphism by a pointed smooth diffeomorphism.
-/

public section

noncomputable section

open Matrix TauCeti TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace Module.Basis

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L)

/-- For the canonical complex orientation of the quotient, the local orientation sign of the
realized matrix at every point is its integer determinant. -/
@[simp]
theorem orientationSign_torusLinearDiffeomorphHom (A : GL ι ℤ)
    (x : AddAction.orbitRel.Quotient L ℂ) :
    orientationSign
        (complexManifoldOrientation ℂ (AddAction.orbitRel.Quotient L ℂ))
        (complexManifoldOrientation ℂ (AddAction.orbitRel.Quotient L ℂ))
        (b.torusLinearDiffeomorphHom A).val x = A.val.det := by
  have hd : ContinuousLinearMap.det (M := ℂ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (b.torusLinearDiffeomorphHom A).val x) = (A.val.det : ℝ) := by
    calc
      _ = ((b.torusLinearLift A).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).det :=
        congrArg (fun D : ℂ →L[ℝ] ℂ ↦ D.det) (b.mfderiv_torusLinearDiffeomorphHom A x)
      _ = _ := by
        rw [ContinuousLinearEquiv.det_coe, LinearEquiv.toLinearEquiv_toContinuousLinearEquiv,
          b.det_torusLinearLift]
  rcases Int.isUnit_iff.mp (show IsUnit A.val.det from (GeneralLinearGroup.det A).isUnit) with h | h
  · rw [h, orientationSign_eq_one_iff,
      isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos, hd, h]
    norm_num
  · rw [h, orientationSign_eq_neg_one_iff,
      isOrientationReversingAt_complexManifoldOrientation_iff_det_neg, hd, h]
    norm_num

/-- The action preserves the complex orientation at a point exactly when its matrix has
determinant one. -/
theorem isOrientationPreservingAt_torusLinearDiffeomorphHom_iff (A : GL ι ℤ)
    (x : AddAction.orbitRel.Quotient L ℂ) :
    IsOrientationPreservingAt
        (complexManifoldOrientation ℂ (AddAction.orbitRel.Quotient L ℂ))
        (complexManifoldOrientation ℂ (AddAction.orbitRel.Quotient L ℂ))
        (b.torusLinearDiffeomorphHom A).val x ↔ A.val.det = 1 := by
  rw [← orientationSign_eq_one_iff, orientationSign_torusLinearDiffeomorphHom]

/-- The action reverses the complex orientation at a point exactly when its matrix has
determinant minus one. -/
theorem isOrientationReversingAt_torusLinearDiffeomorphHom_iff (A : GL ι ℤ)
    (x : AddAction.orbitRel.Quotient L ℂ) :
    IsOrientationReversingAt
        (complexManifoldOrientation ℂ (AddAction.orbitRel.Quotient L ℂ))
        (complexManifoldOrientation ℂ (AddAction.orbitRel.Quotient L ℂ))
        (b.torusLinearDiffeomorphHom A).val x ↔ A.val.det = -1 := by
  rw [← orientationSign_eq_neg_one_iff, orientationSign_torusLinearDiffeomorphHom]

end Module.Basis

namespace UpperHalfPlane

/-- The real linear action of integral invertible matrices in the ordered periods `(1, τ)`. -/
abbrev torusLinearLift (τ : ℍ) : GL (Fin 2) ℤ →* (ℂ ≃ₗ[ℝ] ℂ) :=
  τ.torusPeriod.torusLinearLift

/-- The lift is given by the entrywise real cast of the matrix in the real period basis. -/
theorem torusLinearLift_toLinearMap (τ : ℍ) (A : GL (Fin 2) ℤ) :
    (τ.torusLinearLift A : ℂ →ₗ[ℝ] ℂ) =
      Matrix.toLin (τ.torusPeriod.ofZLatticeBasis ℝ _) (τ.torusPeriod.ofZLatticeBasis ℝ _)
        (A.val.map (Int.castRingHom ℝ)) :=
  τ.torusPeriod.torusLinearLift_toLinearMap A

/-- The lift acts on each ordered period by the corresponding matrix column. -/
theorem torusLinearLift_apply_torusPeriod (τ : ℍ) (A : GL (Fin 2) ℤ) (i : Fin 2) :
    τ.torusLinearLift A (τ.torusPeriod i : ℂ) = ∑ j, (A j i : ℝ) • (τ.torusPeriod j : ℂ) :=
  τ.torusPeriod.torusLinearLift_apply_basis A i

/-- Integral invertible matrices act on the normalized torus by real smooth diffeomorphisms
fixing zero. -/
abbrev torusLinearDiffeomorphHom (τ : ℍ) :
    GL (Fin 2) ℤ →* Diffeomorph.fixingSubgroup (I := 𝓘(ℝ, ℂ)) (n := ∞)
      ({0} : Set τ.ComplexTorus) :=
  τ.torusPeriod.torusLinearDiffeomorphHom

/-- The action sends the class of `z` to the class of its real linear image. -/
theorem torusLinearDiffeomorphHom_mk (τ : ℍ) (A : GL (Fin 2) ℤ) (z : ℂ) :
    (τ.torusLinearDiffeomorphHom A).val (_root_.Quotient.mk _ z) =
      _root_.Quotient.mk _ (τ.torusLinearLift A z) :=
  τ.torusPeriod.torusLinearDiffeomorphHom_mk A z

/-- On each marked first homology class, the action is given by the corresponding matrix
column, with the periods ordered as `(1, τ)`. -/
theorem singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass (τ : ℍ)
    (A : GL (Fin 2) ℤ) (i : Fin 2) :
    ContinuousMap.singularHomologyMap ℤ 1
        (τ.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap (τ.torusPeriodClass i) =
      ∑ j, A j i • τ.torusPeriodClass j := by
  have hperiod (j : Fin 2) :
      τ.torusPeriodClass j =
        τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm
          (τ.torusPeriod j) :=
    (τ.torusPeriodClass_eq_loopClass j 0).trans
      (τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv_symm_apply_eq_loopClass
        0 (τ.torusPeriod j)).symm
  simp only [hperiod]
  exact τ.torusPeriod.singularHomologyMap_torusLinearDiffeomorphHom_basis A i

/-- Every integral first homology automorphism of the normalized torus is induced by a real
smooth diffeomorphism fixing zero. -/
theorem exists_diffeomorph_complexTorus_singularHomologyMap_eq (τ : ℍ)
    (e : ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1) :
    ∃ f : Diffeomorph.fixingSubgroup (I := 𝓘(ℝ, ℂ)) (n := ∞) ({0} : Set τ.ComplexTorus),
      ContinuousMap.singularHomologyMap ℤ 1 f.val.toHomeomorph.toContinuousMap =
        e.toLinearMap := by
  obtain ⟨A, hA⟩ := τ.torusPeriod.exists_torusLinearDiffeomorphHom_singularHomologyMap_eq e
  exact ⟨τ.torusLinearDiffeomorphHom A, hA⟩

/-- In the normalized quotient tangent coordinates the derivative at each point is the real
linear lift. -/
theorem mfderiv_torusLinearDiffeomorphHom (τ : ℍ) (A : GL (Fin 2) ℤ) (x : τ.ComplexTorus) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (τ.torusLinearDiffeomorphHom A).val x =
      ((τ.torusLinearLift A).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) :=
  τ.torusPeriod.mfderiv_torusLinearDiffeomorphHom A x

/-- For the canonical complex orientation, the local sign of the action is the determinant
of the matrix in the ordered periods. -/
theorem orientationSign_torusLinearDiffeomorphHom (τ : ℍ) (A : GL (Fin 2) ℤ)
    (x : τ.ComplexTorus) :
    orientationSign (complexManifoldOrientation ℂ τ.ComplexTorus)
        (complexManifoldOrientation ℂ τ.ComplexTorus) (τ.torusLinearDiffeomorphHom A).val x =
      A.val.det :=
  τ.torusPeriod.orientationSign_torusLinearDiffeomorphHom A x

/-- The action on the normalized torus preserves the complex orientation at a point exactly
when its matrix has determinant one. -/
theorem isOrientationPreservingAt_torusLinearDiffeomorphHom_iff (τ : ℍ) (A : GL (Fin 2) ℤ)
    (x : τ.ComplexTorus) :
    IsOrientationPreservingAt (complexManifoldOrientation ℂ τ.ComplexTorus)
        (complexManifoldOrientation ℂ τ.ComplexTorus) (τ.torusLinearDiffeomorphHom A).val x ↔
      A.val.det = 1 :=
  τ.torusPeriod.isOrientationPreservingAt_torusLinearDiffeomorphHom_iff A x

/-- The action on the normalized torus reverses the complex orientation at a point exactly
when its matrix has determinant minus one. -/
theorem isOrientationReversingAt_torusLinearDiffeomorphHom_iff (τ : ℍ) (A : GL (Fin 2) ℤ)
    (x : τ.ComplexTorus) :
    IsOrientationReversingAt (complexManifoldOrientation ℂ τ.ComplexTorus)
        (complexManifoldOrientation ℂ τ.ComplexTorus) (τ.torusLinearDiffeomorphHom A).val x ↔
      A.val.det = -1 :=
  τ.torusPeriod.isOrientationReversingAt_torusLinearDiffeomorphHom_iff A x

end UpperHalfPlane
