/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Coyoneda
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

/-!
# Hypercohomology of complexes of abelian sheaves

The degree-zero hypercohomology of an object `K` of the derived category of abelian sheaves is
`Hom(ℤ[0], K)`, the morphisms from the constant integral sheaf placed in degree zero. Its shifts
are the higher hypercohomology groups. On degree-zero objects they recover ordinary sheaf
cohomology `Sheaf.functorH`. Along an exact left adjoint with a specified isomorphism between
the constant integral sheaf and its image, they commute with the total right derived functor of
the right adjoint. For sheaves of modules, flat extension and restriction of scalars
are adjoint on the derived categories. This gives the change of coefficients for shifted
morphisms from a chosen sheaf, in particular a constant sheaf in degree zero.
-/

public section

open CategoryTheory Functor DerivedCategory

universe v w

namespace TauCeti.CategoryTheory

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasDerivedCategory.{w} (Sheaf J AddCommGrpCat.{v})]

/-- Degree-zero hypercohomology, the functor `Hom(ℤ[0], -)` on the derived category of abelian
sheaves. Its shifts `(hypercohomology (J := J)).shift n` are the higher hypercohomology groups. -/
noncomputable abbrev hypercohomology :
    DerivedCategory (Sheaf J AddCommGrpCat.{v}) ⥤ AddCommGrpCat.{w} :=
  preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
    ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift ℤ)))))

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

namespace RingHom

open Limits

universe u v'

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {R : Type u} {S : Type v'} [CommRing R] [CommRing S]
  [HasSheafify J (ModuleCat.{max u v'} R)] [HasSheafify J (ModuleCat.{max u v'} S)]
  [HasDerivedCategory.{w} (Sheaf J (ModuleCat.{max u v'} R))]
  [HasDerivedCategory.{w} (Sheaf J (ModuleCat.{max u v'} S))]
  [TauCeti.HasKInjectiveResolutions (Sheaf J (ModuleCat.{max u v'} S))]

/-- Flat extension and restriction of scalars on sheaves give an adjunction on derived
categories. The right derived functor of restriction is identified with its termwise
action using exactness. -/
noncomputable def derivedSheafScalarsAdjunction (φ : R →+* S) (hφ : φ.Flat) :
    letI := φ.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat (J := J) hφ
    letI := φ.preservesFiniteColimits_sheafCompose_restrictScalars (J := J)
    letI := (Sheaf.adjunction J
      (ModuleCat.extendRestrictScalarsAdj.{u, u, v'} φ)).left_adjoint_additive
    (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{u, v', max u v'} φ)).mapDerivedCategory ⊣
      (sheafCompose J (ModuleCat.restrictScalars.{max u v'} φ)).mapDerivedCategory := by
  let adj := Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{u, u, v'} φ)
  letI := φ.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat (J := J) hφ
  letI := φ.preservesFiniteColimits_sheafCompose_restrictScalars (J := J)
  letI := adj.left_adjoint_additive
  let U := sheafCompose J (ModuleCat.restrictScalars.{max u v'} φ)
  exact adj.mapDerivedCategoryAdjunction.ofNatIsoRight U.rightDerivedFunctorIsoMapDerivedCategory

/-- Shifted morphisms from a sheaf into a complex with restricted coefficients are naturally
the shifted morphisms from its extension of scalars into the original complex. Taking the
source to be the constant coefficient sheaf gives the change of coefficients on
hypercohomology. -/
noncomputable def derivedSheafScalarsHomIso (φ : R →+* S) (hφ : φ.Flat)
    (A : Sheaf J (ModuleCat.{max u v'} R)) (n : ℤ) :
    letI := φ.preservesFiniteColimits_sheafCompose_restrictScalars (J := J)
    (sheafCompose J (ModuleCat.restrictScalars.{max u v'} φ)).mapDerivedCategory ⋙
      shiftFunctor _ n ⋙ preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj A)) ≅
    shiftFunctor _ n ⋙ preadditiveCoyoneda.obj (Opposite.op ((singleFunctor _ 0).obj
      ((Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{u, v', max u v'} φ)).obj A))) := by
  letI := φ.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat (J := J) hφ
  letI := φ.preservesFiniteColimits_sheafCompose_restrictScalars (J := J)
  letI := (Sheaf.adjunction J
    (ModuleCat.extendRestrictScalarsAdj.{u, u, v'} φ)).left_adjoint_additive
  let L := Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{u, v', max u v'} φ)
  let U := sheafCompose J (ModuleCat.restrictScalars.{max u v'} φ)
  let Z := (singleFunctor _ 0).obj A
  let e := (L.mapDerivedCategorySingleFunctor 0).app A
  let a := φ.derivedSheafScalarsAdjunction (J := J) hφ
  let ζ := a.compPreadditiveCoyonedaObjIso Z ≪≫ preadditiveCoyoneda.mapIso e.symm.op
  exact (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (U.mapDerivedCategory.commShiftIso n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ ζ

end RingHom
