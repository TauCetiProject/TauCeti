/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Derived adjunction for an exact left adjoint

The derived-category functor of an exact left adjoint is left adjoint to the total right
derived functor of its right adjoint (`Adjunction.mapDerivedCategoryAdjunction`). It is
obtained from the adjunction on homotopy categories `Adjunction.mapHomotopyCategory` by
Mathlib's `CategoryTheory.Adjunction.derived`; its unit and counit are characterized on objects
of the homotopy category. It is compatible with the shifts
(`Adjunction.mapDerivedCategoryAdjunction_commShift`), and the counit transposes the comparison
`R(X)[n] ⟶ RR(X[n])` to the counit of `L ⊣ R` placed in degree `n`
(`Adjunction.mapDerivedCategory_map_rightDerivedFunctorSingleUnit_app_comp_counit_app`).
-/

public section

open CategoryTheory Functor Limits DerivedCategory HomologicalComplex

universe w w' v v' u u'

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

variable [PreservesFiniteLimits L] [TauCeti.HasKInjectiveResolutions D]

/-- An exact left adjoint on abelian categories induces a left adjoint on derived categories
to the total right derived functor of its right adjoint. -/
noncomputable def mapDerivedCategoryAdjunction :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    L.mapDerivedCategory ⊣ R.rightDerivedFunctor := by
  have := a.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  let α := L.mapDerivedCategoryFactorsh.hom
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ L.mapDerivedCategoryFactorsh
  have : (L.mapDerivedCategory ⋙ R.rightDerivedFunctor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight α R.rightDerivedFunctor)
      (HomotopyCategory.quasiIso C (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight
        L.mapDerivedCategoryFactorsh R.rightDerivedFunctor)
  exact (a.mapHomotopyCategory (.up ℤ)).derived (HomotopyCategory.quasiIso C (.up ℤ))
    (HomotopyCategory.quasiIso D (.up ℤ)) α R.rightDerivedFunctorUnith

/-- The unit of the derived adjunction is induced by the unit of the adjunction on homotopy
categories. -/
@[reassoc (attr := simp)]
lemma mapDerivedCategoryAdjunction_unit_fac_app (K : HomotopyCategory C (.up ℤ)) :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    a.mapDerivedCategoryAdjunction.unit.app (Qh.obj K) ≫
        R.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app K) =
      Qh.map ((a.mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        R.rightDerivedFunctorUnith.app ((L.mapHomotopyCategory (.up ℤ)).obj K) := by
  simp [mapDerivedCategoryAdjunction]

/-- The counit of the derived adjunction is induced by the counit of the adjunction on
homotopy categories. -/
@[reassoc (attr := simp)]
lemma mapDerivedCategoryAdjunction_counit_fac_app (K : HomotopyCategory D (.up ℤ)) :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    L.mapDerivedCategory.map (R.rightDerivedFunctorUnith.app K) ≫
        a.mapDerivedCategoryAdjunction.counit.app (Qh.obj K) =
      L.mapDerivedCategoryFactorsh.hom.app ((R.mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((a.mapHomotopyCategory (.up ℤ)).counit.app K) := by
  simp [mapDerivedCategoryAdjunction]

/-- The derived adjunction is compatible with the shifts. -/
instance mapDerivedCategoryAdjunction_commShift :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    a.mapDerivedCategoryAdjunction.CommShift ℤ := by
  have := a.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  refine Adjunction.CommShift.mk' _ _ ?_
  -- On objects of the homotopy category, the unit is the image of the unit on homotopy categories
  -- followed by the comparison `R(K) ⟶ RR(K)`.
  have h : Functor.whiskerLeft Qh a.mapDerivedCategoryAdjunction.unit =
      Qh.rightUnitor.hom ≫ Qh.leftUnitor.inv ≫
      Functor.whiskerRight (a.mapHomotopyCategory (.up ℤ)).unit Qh ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ R.rightDerivedFunctorUnith ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight L.mapDerivedCategoryFactorsh.inv _ ≫
      (Functor.associator _ _ _).hom := by
    ext K
    rw [← cancel_mono (R.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app K))]
    simp [mapDerivedCategoryAdjunction_unit_fac_app, ← Functor.map_comp]
  have : NatTrans.CommShift (Functor.whiskerLeft Qh a.mapDerivedCategoryAdjunction.unit) ℤ := by
    rw [h]
    infer_instance
  have := Localization.essSurj (Qh (C := C)) (HomotopyCategory.quasiIso C (.up ℤ))
  exact TauCeti.natTrans_commShift_of_whiskerLeft (Qh (C := C))

/-- The counit of the derived adjunction transposes the comparison `R(X)[n] ⟶ RR(X[n])` to the
counit `L(R(X)) ⟶ X` placed in degree `n`. -/
@[reassoc]
lemma mapDerivedCategory_map_rightDerivedFunctorSingleUnit_app_comp_counit_app (n : ℤ) (X : D) :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    L.mapDerivedCategory.map ((R.rightDerivedFunctorSingleUnit n).app X) ≫
        a.mapDerivedCategoryAdjunction.counit.app ((singleFunctor D n).obj X) =
      (L.mapDerivedCategorySingleFunctor n).hom.app (R.obj X) ≫
        (singleFunctor D n).map (a.counit.app X) := by
  have := a.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  have hc := a.mapHomologicalComplex_map_mapCochainComplexSingleFunctor_inv_app_comp_counit_app n X
  have h₁ := a.mapDerivedCategoryAdjunction.counit.naturality
    ((quotientCompQhIso D).hom.app ((CochainComplex.singleFunctor D n).obj X) ≫
      (singleFunctorIsoCompQ D n).inv.app X)
  have h₂ := a.mapDerivedCategoryAdjunction_counit_fac_app
    ((HomotopyCategory.quotient D _).obj ((CochainComplex.singleFunctor D n).obj X))
  have h₃ : L.mapDerivedCategory.map (Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map
        ((R.mapCochainComplexSingleFunctor n).inv.app X))) ≫
      L.mapDerivedCategoryFactorsh.hom.app ((R.mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.quotient D (.up ℤ)).obj ((CochainComplex.singleFunctor D n).obj X))) =
      L.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient C (.up ℤ)).obj
          ((CochainComplex.singleFunctor C n).obj (R.obj X))) ≫
        Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
          ((L.mapHomologicalComplex _).map ((R.mapCochainComplexSingleFunctor n).inv.app X))) :=
    L.mapDerivedCategoryFactorsh.hom.naturality _
  have h₄ := L.mapDerivedCategoryFactorsh_hom_app ((CochainComplex.singleFunctor C n).obj (R.obj X))
  have h₅ := (quotientCompQhIso D).hom.naturality
    ((L.mapHomologicalComplex _).map ((R.mapCochainComplexSingleFunctor n).inv.app X) ≫
      (a.mapHomologicalComplex _).counit.app ((CochainComplex.singleFunctor D n).obj X))
  have h₆ := (singleFunctorIsoCompQ D n).inv.naturality (a.counit.app X)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc, Functor.id_map,
    mapHomotopyCategory_counit_app, Functor.comp_obj] at h₁ h₂ h₄
  simp only [Functor.comp_map] at h₅
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₆
  rw [Functor.rightDerivedFunctorSingleUnit_app]
  simp only [Functor.map_comp, Category.assoc]
  -- Transport to the homotopy category, where the counit comparison applies.
  rw [h₁]
  simp only [Functor.comp_obj]
  rw [reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]
  rw [← L.mapDerivedCategory.map_comp_assoc ((quotientCompQhIso C).inv.app _), Iso.inv_hom_id_app]
  simp only [L.mapDerivedCategory.map_id, Category.id_comp]
  rw [← Qh.map_comp_assoc, Functor.mapHomotopyCategoryFactors_inv_app, Category.id_comp,
    ← Qh.map_comp_assoc, ← Functor.map_comp, reassoc_of% h₅]
  -- Cancel the quotient comparison, then use the counit computation on single complexes.
  simp only [Iso.inv_hom_id_app_assoc, hc, Functor.map_comp_assoc, h₆,
    Functor.mapDerivedCategorySingleFunctor_hom_app, Functor.id_obj, Functor.comp_obj,
    Category.assoc]
  -- The cochain single-functor comparison abbreviates
  -- `HomologicalComplex.singleMapHomologicalComplex`.
  rfl

end CategoryTheory.Adjunction
