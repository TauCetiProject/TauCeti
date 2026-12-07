/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Sections

/-!
# Extending the sections of a commutative algebra from the affine site

`AlgebraicGeometry.Scheme.affineSectionsSheafIso` identifies the extension from the affine site with
the original sheaf of algebras, naturally in the algebra. It uses
`Scheme.sectionsSheafFunctor` and `Scheme.affineAlgebraSheafEquiv`.
`CommMon.affineAlgebraSheafEquiv_functor_obj_hom_hom` identifies the affine restriction
of the structure map with the restriction of `CommMon.toSectionsPresheaf`.

## References

* The Stacks Project, Situation 27.3.1 (01LM).
* The Stacks Project, Lemma 27.3.2 (01LN).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

open AffineZariskiSite

noncomputable section

variable {X : Scheme.{u}}

/-- Restricting the algebra's structure map to affine opens gives the natural transformation
used to glue its relative spectrum when the algebra is quasi-coherent. -/
@[simp]
lemma _root_.CategoryTheory.CommMon.affineAlgebraSheafEquiv_functor_obj_hom_hom
    (A : CommMon X.Modules) :
    dsimp% only [CategoryTheory.Under.postEquiv_functor, CategoryTheory.Equivalence.symm_functor,
      CategoryTheory.Under.post_obj, CategoryTheory.Under.mk_right, CategoryTheory.Under.mk_hom,
      CategoryTheory.ObjectProperty.ι_obj]
      ((X.affineAlgebraSheafEquiv.functor.obj ((sectionsSheafFunctor X).obj A)).hom.hom ≫
       (toOpensFunctor X).op.whiskerLeft (eqToHom A.sectionsSheafFunctor_obj_right_obj) =
         (toOpensFunctor X).op.whiskerLeft A.toSectionsPresheaf) := by
  -- The Mathlib restriction functor acts by precomposition with `(toOpensFunctor X).op`.
  exact (Functor.whiskerLeft_comp (toOpensFunctor X).op _ _).symm.trans
    (congrArg ((toOpensFunctor X).op.whiskerLeft) A.sectionsSheafFunctor_obj_hom_hom)

/-- Extending the affine restriction of the section sheaf back to the Zariski site recovers
the original sheaf of algebras. The isomorphism is natural in the algebra and commutes with
the maps from the structure sheaf. -/
def affineSectionsSheafIso (X : Scheme.{u}) :
    sectionsSheafFunctor X ⋙
      (X.affineAlgebraSheafEquiv.functor ⋙ X.affineAlgebraSheafEquiv.inverse) ≅
    sectionsSheafFunctor X :=
  Functor.isoWhiskerLeft _ X.affineAlgebraSheafEquiv.unitIso.symm ≪≫
    Functor.rightUnitor _

/-- The forward comparison is the inverse unit of affine restriction on sheaves of
algebras. -/
@[simp]
lemma affineSectionsSheafIso_hom_app (X : Scheme.{u}) (A : CommMon X.Modules) :
    (affineSectionsSheafIso X).hom.app A =
      X.affineAlgebraSheafEquiv.unitIso.inv.app ((sectionsSheafFunctor X).obj A) := by
  simp only [affineSectionsSheafIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Iso.symm_hom, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
  exact Category.comp_id _

/-- The inverse comparison is the unit of affine restriction on sheaves of algebras. -/
@[simp]
lemma affineSectionsSheafIso_inv_app (X : Scheme.{u}) (A : CommMon X.Modules) :
    (affineSectionsSheafIso X).inv.app A =
      X.affineAlgebraSheafEquiv.unitIso.hom.app ((sectionsSheafFunctor X).obj A) := by
  simp only [affineSectionsSheafIso, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Iso.symm_inv, Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, Category.id_comp]

end

end AlgebraicGeometry.Scheme
