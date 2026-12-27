/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Modification

/-!
# Matrices of rational changes of bundle

In generic bases the matrix of a horizontal map satisfies σ(H) A = B H. The
matrix of a modified connection is thus obtained by the gauge action of the
generic change of bundle.
-/

public section

open CategoryTheory Module Matrix AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The generic matrix of a horizontal map intertwines the system matrices, with
the pullback applied to its entries on the left. -/
theorem WithRationalHom.fiberMap_toMatrix_map_mul_systemMatrix
    {E F : WithRationalHom σ} (f : E ⟶ F)
    (b : Basis ι X.functionField ((genericFiber X).obj E.bundle).obj)
    (c : Basis κ X.functionField ((genericFiber X).obj F.bundle).obj) :
    let H := LinearMap.toMatrix b c (fiberMap f).hom.hom
    H.map σ.hom.functionFieldMap.hom * (E.toFrobeniusModule.obj.systemMatrix b).val =
      (F.toFrobeniusModule.obj.systemMatrix c).val * H := by
  have h := (FrobeniusModuleCat.homEquivMatrix (M := E.toFrobeniusModule.obj)
    (N := F.toFrobeniusModule.obj) b c f.hom.hom).property
  rw [FrobeniusModuleCat.homEquivMatrix_apply, ← fiberMap_hom] at h
  exact h

/-- A rational change of bundle acts on the system matrix by the twisted gauge action. -/
theorem systemMatrix_modify (A : RationalDifferenceConnection σ)
    {F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj A.bundle ≅ (genericFiber X).obj F)
    (b : Basis ι X.functionField ((genericFiber X).obj A.bundle).obj)
    (c : Basis ι X.functionField ((genericFiber X).obj F).obj)
    (G : GL ι X.functionField) (hG : LinearMap.toMatrix b c g.hom.hom.hom = G.val) :
    (A.modify g).toFrobeniusModule.obj.systemMatrix c =
      GeneralLinearGroup.map σ.hom.functionFieldMap.hom G *
        A.toFrobeniusModule.obj.systemMatrix b * G⁻¹ := by
  have h := WithRationalHom.fiberMap_toMatrix_map_mul_systemMatrix (A.modifyIso g).hom b c
  rw [fiberMap_modifyIso_hom] at h
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Units.ext
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, ← hG]
  -- The functor toWithRationalHom is definitionally the identity on objects.
  exact h.symm

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
