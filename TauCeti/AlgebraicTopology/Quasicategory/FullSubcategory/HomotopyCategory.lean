/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Homotopy categories of full functor quasicategories

Taking the homotopy category of a full subquasicategory is equivalent to taking
the corresponding full subcategory of the homotopy category. For a property of
functors this identifies the resulting category with a full subcategory of the
hom-category in the bicategory of quasicategories.
-/

public section

open CategoryTheory Simplicial MonoidalClosed

universe u

namespace SSet

open HomotopyCategory

namespace fullEnhancedSubcategory

variable {X : SSet.{u}} (Q : ObjectProperty X.HomotopyCategory)

/-- The full subquasicategory on the vertices whose classes satisfy `Q`. -/
abbrev onClasses : X.Subcomplex := X.fullEnhancedSubcategory fun x ↦ Q (mk x)

/-- The inclusion followed by passage to homotopy categories, with restricted target. -/
noncomputable def onClassesFunctor :
    (onClasses Q : SSet).HomotopyCategory ⥤ Q.FullSubcategory :=
  Q.lift (mapHomotopyCategory (onClasses Q).ι) fun x ↦
    (mem_fullEnhancedSubcategory_obj_zero_iff (fun y ↦ Q (mk y)) _).1
      (objEquiv x).property

theorem surjective_onClassesFunctor : Function.Surjective (onClassesFunctor Q).obj := by
  rintro ⟨x, hx⟩
  have h : objEquiv x ∈ (onClasses Q).obj (.op ⦋0⦌) :=
    (mem_fullEnhancedSubcategory_obj_zero_iff (fun y ↦ Q (mk y)) _).2 hx
  exact ⟨mk ⟨objEquiv x, h⟩, rfl⟩

/-- The restricted functor on homotopy categories is fully faithful. -/
noncomputable def fullyFaithfulOnClassesFunctor [Quasicategory X] :
    (onClassesFunctor Q).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := Q.ι)
    (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory (onClasses Q).ι))

instance [Quasicategory X] : (onClassesFunctor Q).IsEquivalence where
  full := (fullyFaithfulOnClassesFunctor Q).full
  faithful := (fullyFaithfulOnClassesFunctor Q).faithful
  essSurj := Functor.essSurj_of_surj (surjective_onClassesFunctor Q)

/-- Homotopy categories commute with restriction to a full subcategory. -/
noncomputable def homotopyCategoryEquivalence [Quasicategory X] :
    (onClasses Q : SSet).HomotopyCategory ≌ Q.FullSubcategory :=
  (onClassesFunctor Q).asEquivalence

end fullEnhancedSubcategory

namespace QCat

variable {C D : QCat.{u}}

/-- The underlying hom-category functor of the bicategory of quasicategories. -/
@[expose] noncomputable def homToFunctorCategory (C D : QCat.{u}) :
    (C ⟶ D) ⥤ ((ihom C.obj).obj D.obj).HomotopyCategory where
  obj F := CatEnrichedOrdinary.homEquiv F
  map α := α.base
  map_id _ := rfl
  map_comp _ _ := rfl

instance (C D : QCat.{u}) : (homToFunctorCategory C D).Full where
  map_surjective f := ⟨CatEnrichedOrdinary.Hom.mk f, rfl⟩

instance (C D : QCat.{u}) : (homToFunctorCategory C D).Faithful where
  map_injective h := congrArg CatEnrichedOrdinary.Hom.mk h

variable (P : ObjectProperty (C ⟶ D))

/-- The corresponding property of objects of the homotopy category of functors. -/
abbrev homotopyFunctorProperty :
    ObjectProperty ((ihom C.obj).obj D.obj).HomotopyCategory :=
  fun x ↦ P (CatEnrichedOrdinary.homEquiv.symm x)

/-- The full quasicategory on the functors satisfying `P`. -/
abbrev fullFunctorCategory : ((ihom C.obj).obj D.obj).Subcomplex :=
  fullEnhancedSubcategory.onClasses (homotopyFunctorProperty P)

theorem mem_fullFunctorCategory_iff (F : C ⟶ D) :
    (ihomObj₀Equiv C.obj D.obj).symm F.hom ∈ (fullFunctorCategory P).obj (.op ⦋0⦌) ↔ P F := by
  rw [fullFunctorCategory, fullEnhancedSubcategory.onClasses,
    mem_fullEnhancedSubcategory_obj_zero_iff, ← homEquiv_eq_mk]
  exact iff_of_eq (congrArg P (Equiv.symm_apply_apply _ _))

/-- The full subcategory of the hom-category maps to the corresponding full subcategory
of the homotopy category of functors. -/
noncomputable def restrictedHomFunctor :
    P.FullSubcategory ⥤ (homotopyFunctorProperty P).FullSubcategory :=
  (homotopyFunctorProperty P).lift (P.ι ⋙ homToFunctorCategory C D) fun F ↦ by
    change P (CatEnrichedOrdinary.homEquiv.symm (CatEnrichedOrdinary.homEquiv F.obj))
    exact (congrArg P (Equiv.symm_apply_apply _ F.obj)).symm ▸ F.property

theorem surjective_restrictedHomFunctor : Function.Surjective (restrictedHomFunctor P).obj := by
  rintro ⟨x, hx⟩
  refine ⟨⟨CatEnrichedOrdinary.homEquiv.symm x, hx⟩, ObjectProperty.FullSubcategory.ext ?_⟩
  exact Equiv.apply_symm_apply _ _

instance : (restrictedHomFunctor P).IsEquivalence where
  full := by unfold restrictedHomFunctor; infer_instance
  faithful := by unfold restrictedHomFunctor; infer_instance
  essSurj := Functor.essSurj_of_surj (surjective_restrictedHomFunctor P)

/-- Full functor quasicategories recover the full hom-categories after truncation. -/
noncomputable def fullFunctorCategoryEquivalence :
    (fullFunctorCategory P : SSet).HomotopyCategory ≌ P.FullSubcategory :=
  (fullEnhancedSubcategory.homotopyCategoryEquivalence (homotopyFunctorProperty P)).trans
    (restrictedHomFunctor P).asEquivalence.symm

/-- The vertex of the full functor category attached to a functor and its proof. -/
noncomputable def fullFunctorVertex (F : P.FullSubcategory) :
    (fullFunctorCategory P : SSet) _⦋0⦌ :=
  ⟨_, (mem_fullFunctorCategory_iff P F.obj).2 F.property⟩

/-- Applying the equivalence to the class of a functor returns that functor. -/
noncomputable def fullFunctorCategoryObjIso (F : P.FullSubcategory) :
    (fullFunctorCategoryEquivalence P).functor.obj (mk (fullFunctorVertex P F)) ≅ F := by
  have h : (fullEnhancedSubcategory.onClassesFunctor (homotopyFunctorProperty P)).obj
      (mk (fullFunctorVertex P F)) = (restrictedHomFunctor P).obj F :=
    ObjectProperty.FullSubcategory.ext (homEquiv_eq_mk F.obj).symm
  exact (restrictedHomFunctor P).asEquivalence.inverse.mapIso (eqToIso h) ≪≫
    (restrictedHomFunctor P).asEquivalence.unitIso.symm.app F

end QCat

end SSet
