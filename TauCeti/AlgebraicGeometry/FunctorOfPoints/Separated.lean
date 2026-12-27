/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated

/-!
# Separated functors of points

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ` over a commutative ring `R`.
Read on commutative `R`-algebras through `opOp (CommAlgCat R)`, it is separated
(`CategoryTheory.Functor.IsSeparated`) for the underlying rings when the locus where two points
`x, y ∈ F(A)` agree is cut out by an ideal of `A`. This file states that condition directly in
terms of the restriction maps `F.map φ.op.op` and the kernels of the algebra maps `φ : A ⟶ B`.

## Main results

* `TauCeti.FunctorOfPoints.isSeparated_opOp_comp_iff`: separatedness of a presheaf on the affine
  site, in terms of algebra maps.
-/

public section

open CategoryTheory Opposite

universe w v u

namespace TauCeti.FunctorOfPoints

/-- A presheaf `F` on the affine site is separated iff for all points `x, y ∈ F(A)` there is an
ideal `J` of `A` such that `x` and `y` agree after `φ : A ⟶ B` exactly when `φ` kills `J`. -/
theorem isSeparated_opOp_comp_iff {R : Type u} [CommRing R]
    {F : (CommAlgCat.{v} R)ᵒᵖᵒᵖ ⥤ Type w} :
    (opOp (CommAlgCat.{v} R) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{v} R) CommRingCat) ↔
      ∀ ⦃A : CommAlgCat.{v} R⦄ (x y : F.obj (op (op A))),
        ∃ J : Ideal A, ∀ ⦃B : CommAlgCat.{v} R⦄ (φ : A ⟶ B),
          F.map φ.op.op x = F.map φ.op.op y ↔ J ≤ RingHom.ker (φ.hom : A →+* B) := by
  simp only [Functor.isSeparated_iff, Functor.comp_obj, opOp_obj,
    CommAlgCat.forget₂_commRingCat_obj, Functor.comp_map, opOp_map,
    CommAlgCat.forget₂_commRingCat_map, CommRingCat.hom_ofHom]

end TauCeti.FunctorOfPoints
