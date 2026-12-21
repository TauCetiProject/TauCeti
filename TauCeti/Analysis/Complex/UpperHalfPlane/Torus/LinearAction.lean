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
* `UpperHalfPlane.torusLinearLift_apply_one` and `UpperHalfPlane.torusLinearLift_apply_coe`
  compute the real lift on the two ordered periods of a normalized torus.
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

/-- The lift sends the first period `1` to the combination given by the first matrix column. -/
@[simp]
theorem torusLinearLift_apply_one (τ : ℍ) (A : GL (Fin 2) ℤ) :
    τ.torusPeriod.torusLinearLift A 1 = (A 0 0 : ℂ) + (A 1 0 : ℂ) * τ := by
  simpa only [coe_torusPeriod, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, Complex.ofReal_intCast, mul_one] using
    τ.torusPeriod.torusLinearLift_apply_basis A 0

/-- The lift sends the second period `τ` to the combination given by the second matrix column. -/
@[simp]
theorem torusLinearLift_apply_coe (τ : ℍ) (A : GL (Fin 2) ℤ) :
    τ.torusPeriod.torusLinearLift A (τ : ℂ) = (A 0 1 : ℂ) + (A 1 1 : ℂ) * τ := by
  simpa only [coe_torusPeriod, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul, Complex.ofReal_intCast, mul_one] using
    τ.torusPeriod.torusLinearLift_apply_basis A 1

/-- On each marked first homology class, the action is given by the corresponding matrix
column, with the periods ordered as `(1, τ)`. -/
theorem singularHomologyMap_torusLinearDiffeomorphHom_torusPeriodClass (τ : ℍ)
    (A : GL (Fin 2) ℤ) (i : Fin 2) :
    ContinuousMap.singularHomologyMap ℤ 1
        (τ.torusPeriod.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap
        (τ.torusPeriodClass i) =
      ∑ j, A j i • τ.torusPeriodClass j := by
  let e := τ.periodPair.lattice.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
  have hclass (j : Fin 2) : τ.torusPeriodClass j = e.symm (τ.torusPeriod j) :=
    e.eq_symm_apply.mpr (Subtype.ext
      ((τ.orbitRelQuotientFirstHomologyEquiv_torusPeriodClass j).trans (τ.coe_torusPeriod j).symm))
  simpa only [hclass] using
    τ.torusPeriod.singularHomologyMap_torusLinearDiffeomorphHom_basis A i

/-- Every integral first homology automorphism of the normalized torus is induced by a real
smooth diffeomorphism fixing zero. -/
theorem exists_diffeomorph_complexTorus_singularHomologyMap_eq (τ : ℍ)
    (e : ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of τ.ComplexTorus)).homology 1) :
    ∃ f : Diffeomorph.fixingSubgroup (I := 𝓘(ℝ, ℂ)) (n := ∞) ({0} : Set τ.ComplexTorus),
      ContinuousMap.singularHomologyMap ℤ 1 f.val.toHomeomorph.toContinuousMap =
        e.toLinearMap := by
  obtain ⟨A, hA⟩ := τ.torusPeriod.exists_torusLinearDiffeomorphHom_singularHomologyMap_eq e
  exact ⟨τ.torusPeriod.torusLinearDiffeomorphHom A, hA⟩

end UpperHalfPlane
