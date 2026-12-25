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

omit [TauCeti.HasKInjectiveResolutions D] in
@[reassoc]
private lemma mapDerivedCategoryFactorsh_quotient_hom_app [PreservesFiniteColimits L] [L.Additive]
    (K : CochainComplex C ℤ) :
    L.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient C (.up ℤ)).obj K) ≫
        (quotientCompQhIso D).hom.app ((L.mapHomologicalComplex (.up ℤ)).obj K) =
      L.mapDerivedCategory.map ((quotientCompQhIso C).hom.app K) ≫
        L.mapDerivedCategoryFactors.hom.app K := by
  have hL := L.mapDerivedCategoryFactorsh_hom_app K
  simp only [Functor.mapHomotopyCategoryFactors_inv_app, Qh.map_id, Functor.comp_obj,
    Category.comp_id] at hL
  rw [hL, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- Precomposing the derived counit with the degreewise comparison gives the localized
cochain counit on every representative. -/
@[reassoc (attr := simp)]
lemma mapDerivedCategoryAdjunction_counit_fac_app_Q_obj
    (I : CochainComplex D ℤ) :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    L.mapDerivedCategory.map (R.rightDerivedFunctorUnit.app I) ≫
      a.mapDerivedCategoryAdjunction.counit.app (Q.obj I) =
      L.mapDerivedCategoryFactors.hom.app ((R.mapHomologicalComplex (.up ℤ)).obj I) ≫
        Q.map ((a.mapHomologicalComplex (.up ℤ)).counit.app I) := by
  have := a.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  let J := (R.mapHomologicalComplex (.up ℤ)).obj I
  let ε := (a.mapHomologicalComplex (.up ℤ)).counit.app I
  have h := a.mapDerivedCategoryAdjunction.counit.naturality ((quotientCompQhIso D).hom.app I)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_map] at h
  have hq := (quotientCompQhIso D).hom.naturality ε
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, J] at hq
  rw [R.rightDerivedFunctorUnit_app]
  simp only [Functor.mapHomotopyCategoryFactors_inv_app, (Qh (C := C)).map_id,
    Functor.map_comp, Category.assoc, h]
  rw [a.mapDerivedCategoryAdjunction_counit_fac_app_assoc,
    Adjunction.mapHomotopyCategory_counit_app]
  -- Naturality of the quotient comparison brings its component at `L.obj J` next to
  -- the homotopy factor, where the shared comparison applies.
  dsimp only [Functor.comp_obj, Functor.id_obj, J]
  rw [hq]
  simp only [L.mapDerivedCategory.map_id, Category.id_comp]
  calc
    _ = L.mapDerivedCategory.map ((quotientCompQhIso C).inv.app J) ≫
        L.mapDerivedCategory.map ((quotientCompQhIso C).hom.app J) ≫
          L.mapDerivedCategoryFactors.hom.app J ≫ Q.map ε :=
      congrArg (L.mapDerivedCategory.map ((quotientCompQhIso C).inv.app J) ≫ ·)
        (mapDerivedCategoryFactorsh_quotient_hom_app_assoc (L := L) J (Q.map ε))
    _ = _ := by
      rw [← L.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app,
        L.mapDerivedCategory.map_id, Category.id_comp]

/-- The derived unit followed by the localization factor is the localized cochain unit
followed by the degreewise comparison. -/
@[reassoc (attr := simp)]
lemma mapDerivedCategoryAdjunction_unit_fac_app_Q_obj (K : CochainComplex C ℤ) :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    a.mapDerivedCategoryAdjunction.unit.app (Q.obj K) ≫
        R.rightDerivedFunctor.map (L.mapDerivedCategoryFactors.hom.app K) =
      Q.map ((a.mapHomologicalComplex (.up ℤ)).unit.app K) ≫
        R.rightDerivedFunctorUnit.app ((L.mapHomologicalComplex (.up ℤ)).obj K) := by
  have := a.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  let η := (a.mapHomologicalComplex (.up ℤ)).unit.app K
  have h := a.mapDerivedCategoryAdjunction.unit.naturality ((quotientCompQhIso C).hom.app K)
  have hq := (quotientCompQhIso C).hom.naturality η
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h hq
  apply (cancel_epi ((quotientCompQhIso C).hom.app K)).1
  rw [← Category.assoc, h, Category.assoc, ← R.rightDerivedFunctor.map_comp,
    ← mapDerivedCategoryFactorsh_quotient_hom_app, R.rightDerivedFunctor.map_comp,
    a.mapDerivedCategoryAdjunction_unit_fac_app_assoc,
    Adjunction.mapHomotopyCategory_unit_app]
  rw [R.rightDerivedFunctorUnit_app]
  simp only [Functor.mapHomotopyCategoryFactors_inv_app, (Qh (C := C)).map_id,
    Functor.comp_obj, Category.id_comp]
  rw [← reassoc_of% hq, Iso.hom_inv_id_app_assoc]
  simp only [Functor.mapHomotopyCategory_obj_quotient_obj, η]

/-- If the degreewise comparison is invertible at `I`, the derived counit at `Q.obj I`
is the localized cochain counit after the inverse comparison and the localization factor. -/
@[reassoc]
lemma mapDerivedCategoryAdjunction_counit_app_Q_obj (I : CochainComplex D ℤ) :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    ∀ [IsIso (R.rightDerivedFunctorUnit.app I)],
      a.mapDerivedCategoryAdjunction.counit.app (Q.obj I) =
        L.mapDerivedCategory.map (inv (R.rightDerivedFunctorUnit.app I)) ≫
          L.mapDerivedCategoryFactors.hom.app ((R.mapHomologicalComplex (.up ℤ)).obj I) ≫
            Q.map ((a.mapHomologicalComplex (.up ℤ)).counit.app I) := by
  have := a.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  intro _
  rw [← a.mapDerivedCategoryAdjunction_counit_fac_app_Q_obj I,
    ← L.mapDerivedCategory.map_comp_assoc,
    IsIso.inv_hom_id, L.mapDerivedCategory.map_id, Category.id_comp]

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
    ((singleFunctorIsoCompQ D n).inv.app X)
  have h₂ := L.mapDerivedCategoryFactors_hom_naturality
    ((R.mapCochainComplexSingleFunctor n).inv.app X)
  have h₃ := (singleFunctorIsoCompQ D n).inv.naturality (a.counit.app X)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h₁ h₃
  dsimp only [Functor.comp_obj] at h₂
  rw [Functor.rightDerivedFunctorSingleUnit_app_eq]
  simp only [Functor.map_comp, Category.assoc, h₁]
  rw [a.mapDerivedCategoryAdjunction_counit_fac_app_Q_obj_assoc, reassoc_of% h₂,
    ← Q.map_comp_assoc, hc]
  simp only [Q.map_comp, Category.assoc, h₃, Functor.mapDerivedCategorySingleFunctor_hom_app]
  simp only [Functor.mapCochainComplexSingleFunctor]

end CategoryTheory.Adjunction
