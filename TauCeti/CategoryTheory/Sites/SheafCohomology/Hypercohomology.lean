/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Coyoneda
public import TauCeti.Algebra.Homology.DerivedCategory.RingAction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Hypercohomology of complexes of abelian sheaves

The degree-zero hypercohomology of an object `K` of the derived category of abelian sheaves is
`Hom(ℤ[0], K)`, the morphisms from the constant integral sheaf placed in degree zero. Its shifts
are the higher hypercohomology groups.
An action on a cochain complex induces the scalar action
on these groups by applying `RingHom.derivedHomAction` to the source `hypercohomologySource`.
On degree-zero objects they recover ordinary sheaf
cohomology `Sheaf.functorH`. Along an exact left adjoint with a specified isomorphism between
the constant integral sheaf and its image, they commute with the total right derived functor of
the right adjoint.
-/

public section

open CategoryTheory Functor DerivedCategory

universe v w

namespace TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]

/-- The constant integral sheaf in degree zero, representing hypercohomology. -/
noncomputable abbrev hypercohomologySource : DerivedCategory (Sheaf J AddCommGrpCat.{v}) :=
  (singleFunctor _ 0).obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))

/-- Degree-zero hypercohomology, the functor `Hom(ℤ[0], -)` on the derived category of abelian
sheaves. Its shifts `(hypercohomology (J := J)).shift n` are the higher hypercohomology groups.
An action on a cochain complex induces the scalar action
on these groups by applying `RingHom.derivedHomAction` to the source `hypercohomologySource`. -/
noncomputable abbrev hypercohomology :
    DerivedCategory (Sheaf J AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{w} :=
  preadditiveCoyoneda.obj (Opposite.op hypercohomologySource)

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- On degree-zero objects, degree-`p` hypercohomology is ordinary sheaf cohomology. -/
noncomputable def singleFunctorCompHypercohomologyShiftIso (p : ℕ) :
    singleFunctor (Sheaf J AddCommGrpCat.{v}) 0 ⋙
        (hypercohomology (J := J)).shift (p : ℤ) ≅ Sheaf.functorH J p :=
  isoWhiskerLeft _ ((hypercohomology (J := J)).isoShift (p : ℤ)).symm ≪≫
    (Abelian.extFunctorObjIsoPreadditiveCoyoneda _ p).symm ≪≫ extFunctorObjIsoFunctorH p

/-- The comparison with sheaf cohomology undoes the shift identification and takes the `Ext`
class of the resulting shifted morphism. -/
lemma singleFunctorCompHypercohomologyShiftIso_hom_app_apply (p : ℕ)
    (F : Sheaf J AddCommGrpCat.{v})
    (x : ((hypercohomology (J := J)).shift (p : ℤ)).obj ((singleFunctor _ 0).obj F)) :
    (singleFunctorCompHypercohomologyShiftIso p).hom.app F x =
      Abelian.Ext.homAddEquiv.symm
        (((hypercohomology (J := J)).isoShift (p : ℤ)).inv.app _ x) := by
  exact (extFunctorObjIsoFunctorH_hom_app_apply p _).trans
    (Abelian.extFunctorObjIsoPreadditiveCoyoneda_inv_app_apply _ _ _)

/-- The inverse comparison sends a cohomology class to its underlying shifted morphism, followed
by the shift identification. -/
lemma singleFunctorCompHypercohomologyShiftIso_inv_app_apply (p : ℕ)
    (F : Sheaf J AddCommGrpCat.{v}) (x : Sheaf.H F p) :
    (singleFunctorCompHypercohomologyShiftIso p).inv.app F x =
      ((hypercohomology (J := J)).isoShift (p : ℤ)).hom.app _ x.hom := by
  exact congrArg (((hypercohomology (J := J)).isoShift (p : ℤ)).hom.app _)
    ((congrArg _ (extFunctorObjIsoFunctorH_inv_app_apply p x)).trans
      (Abelian.extFunctorObjIsoPreadditiveCoyoneda_hom_app_apply _ _ x))

end TauCeti.CategoryTheory

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{v})]
  [TauCeti.HasKInjectiveResolutions (Sheaf K AddCommGrpCat.{v})]
  (pf : Sheaf K AddCommGrpCat.{v} ⥤ Sheaf J AddCommGrpCat.{v})

variable {pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v}}
  [Limits.PreservesFiniteLimits pb] (adj : pb ⊣ pf)
  (c : (constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)) ≅
    pb.obj ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ))))

/-- Hypercohomology commutes with the total derived pushforward when the exact pullback
carries the constant integral sheaf to the constant integral sheaf. -/
noncomputable def rightDerivedFunctorCompHypercohomologyShiftIso (n : ℤ) :
    letI := adj.isLeftAdjoint
    letI := pb.additive_of_preserves_binary_products
    letI := adj.right_adjoint_additive
    pf.rightDerivedFunctor ⋙ ((hypercohomology (J := J)).shift n) ≅
      (hypercohomology (J := K)).shift n := by
  have := adj.isLeftAdjoint
  have := pb.additive_of_preserves_binary_products
  have := adj.right_adjoint_additive
  let Z := (singleFunctor (Sheaf J AddCommGrpCat.{v}) 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let Z' := (singleFunctor (Sheaf K AddCommGrpCat.{v}) 0).obj
    ((constantSheaf K AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))
  let e : Z' ≅ pb.mapDerivedCategory.obj Z :=
    (singleFunctor _ 0).mapIso c ≪≫ (pb.mapDerivedCategorySingleFunctor 0).symm.app _
  let a := adj.mapDerivedCategoryAdjunction
  let ζ : pf.rightDerivedFunctor ⋙ (hypercohomology (J := J)) ≅
      hypercohomology (J := K) :=
    a.compPreadditiveCoyonedaObjIso Z ≪≫ preadditiveCoyoneda.mapIso e.op
  exact isoWhiskerLeft _ ((hypercohomology (J := J)).isoShift n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (pf.rightDerivedFunctor.commShiftIso n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ ζ ≪≫
    (hypercohomology (J := K)).isoShift n

/-- The comparison undoes the shift identification, commutes the shift past the derived
pushforward, transposes along the derived adjunction, precomposes with the comparison of
constant sheaves and reapplies the shift identification. -/
lemma rightDerivedFunctorCompHypercohomologyShiftIso_hom_app_apply (n : ℤ)
    (X : DerivedCategory (Sheaf K AddCommGrpCat.{v})) :
    letI := adj.isLeftAdjoint
    letI := pb.additive_of_preserves_binary_products
    letI := adj.right_adjoint_additive
    ∀ y : ((hypercohomology (J := J)).shift n).obj (pf.rightDerivedFunctor.obj X),
    (rightDerivedFunctorCompHypercohomologyShiftIso pf adj c n).hom.app X y =
      ((hypercohomology (J := K)).isoShift n).hom.app X
        (((singleFunctor _ 0).map c.hom ≫ (pb.mapDerivedCategorySingleFunctor 0).inv.app _) ≫
          (adj.mapDerivedCategoryAdjunction.homEquiv _ _).symm
            (((hypercohomology (J := J)).isoShift n).inv.app _ y ≫
              (pf.rightDerivedFunctor.commShiftIso n).inv.app X)) := by
  intro y
  rw [← Adjunction.compPreadditiveCoyonedaObjIso_hom_app_apply]
  -- The rest of the comparison is a composite of isomorphisms that unfolds definitionally.
  rfl

end CategoryTheory.Functor
