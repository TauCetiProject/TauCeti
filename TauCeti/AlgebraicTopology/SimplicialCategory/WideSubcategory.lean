/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.CategoryTheory.Widesubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Core

/-!
# Wide subcategories of simplicial categories

A multiplicative property of morphisms singles out a full subcomplex in each mapping
simplicial set. Composition restricts to these subcomplexes, giving a simplicial enrichment
of the wide subcategory. Local Kan fibrancy passes to this enrichment.

This lets us select classes of functors in the simplicial category of quasicategories
without losing the higher simplices between the selected functors.
-/

public section

open CategoryTheory SimplicialCategory EnrichedCategory MonoidalCategory Simplicial SSet

universe v u

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

/-- The vertex representing a composite is the composite of the representing vertices. -/
theorem homEquiv'_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv' X Z (f ≫ g) =
      (sHomComp X Y Z).app _ (homEquiv' X Y f, homEquiv' Y Z g) := by
  unfold homEquiv'
  rw [Equiv.trans_apply, eHomEquiv_comp]
  rfl

end CategoryTheory.SimplicialCategory

namespace CategoryTheory.WideSubcategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {P : MorphismProperty C} [P.IsMultiplicative]

/-- The mapping simplicial set of the wide subcategory, as a subcomplex of
the original mapping simplicial set. -/
@[expose] def mappingSubcomplex (X Y : WideSubcategory P) : (sHom X.obj Y.obj).Subcomplex :=
  fullEnhancedSubcategory _ fun x ↦ P ((homEquiv' X.obj Y.obj).symm x)

theorem mem_mappingSubcomplex_iff (X Y : WideSubcategory P) (f : X.obj ⟶ Y.obj) :
    homEquiv' X.obj Y.obj f ∈ (mappingSubcomplex X Y).obj (.op ⦋0⦌) ↔ P f := by
  rw [mappingSubcomplex, mem_fullEnhancedSubcategory_obj_zero_iff, Equiv.symm_apply_apply]

lemma range_id_le (X : WideSubcategory P) :
    Subcomplex.range (eId SSet X.obj) ≤ mappingSubcomplex X X := by
  rw [mappingSubcomplex, range_le_fullEnhancedSubcategory_iff, ← eHomEquiv_id]
  rintro ⟨⟩
  change P ((homEquiv' _ _).symm (homEquiv' X.obj X.obj (𝟙 _)))
  rw [Equiv.symm_apply_apply]
  exact P.id_mem _

lemma range_comp_le (X Y Z : WideSubcategory P) :
    Subcomplex.range (((mappingSubcomplex X Y).ι ⊗ₘ (mappingSubcomplex Y Z).ι) ≫
      sHomComp X.obj Y.obj Z.obj) ≤ mappingSubcomplex X Z := by
  apply (range_le_fullEnhancedSubcategory_iff _ _).2
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  obtain ⟨f, rfl⟩ := (homEquiv' _ _).surjective x
  obtain ⟨g, rfl⟩ := (homEquiv' _ _).surjective y
  change P ((homEquiv' X.obj Z.obj).symm ((sHomComp X.obj Y.obj Z.obj).app _
    (homEquiv' _ _ f, homEquiv' _ _ g)))
  rw [← homEquiv'_comp, Equiv.symm_apply_apply]
  exact P.comp_mem f g ((mem_mappingSubcomplex_iff X Y f).1 hx)
    ((mem_mappingSubcomplex_iff Y Z g).1 hy)

noncomputable instance instEnrichedCategory : EnrichedCategory SSet.{v} (WideSubcategory P) where
  Hom A B := mappingSubcomplex A B
  id A := Subcomplex.lift _ (range_id_le A)
  comp A B C := Subcomplex.lift _ (range_comp_le A B C)
  id_comp A B := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerRight_comp_tensorHom_assoc,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id, Category.id_comp]
  comp_id A B := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerLeft_comp_tensorHom_assoc,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id, Category.id_comp]
  assoc A B C D := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      ← associator_inv_naturality_assoc, e_assoc]

/-- A morphism of the wide subcategory is exactly a vertex of its mapping subcomplex. -/
def mappingVertexEquiv (X Y : WideSubcategory P) :
    (X ⟶ Y) ≃ (mappingSubcomplex X Y : SSet) _⦋0⦌ where
  toFun f := ⟨homEquiv' _ _ f.hom, (mem_mappingSubcomplex_iff X Y _).2 f.property⟩
  invFun x := ⟨(homEquiv' _ _).symm x.val,
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property⟩
  left_inv _ := hom_ext P (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

lemma mappingVertexEquiv_ι {X Y : WideSubcategory P} (f : X ⟶ Y) :
    (SSet.unitHomEquiv _).symm (mappingVertexEquiv _ _ f) ≫ (mappingSubcomplex X Y).ι =
      eHomEquiv SSet f.hom := by
  apply (SSet.unitHomEquiv _).injective
  change ((SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm
    (mappingVertexEquiv _ _ f))).val) = homEquiv' _ _ f.hom
  rw [Equiv.apply_symm_apply]
  rfl

noncomputable instance instSimplicialCategory : SimplicialCategory (WideSubcategory P) where
  homEquiv {X Y} := (mappingVertexEquiv X Y).trans (SSet.unitHomEquiv _).symm
  homEquiv_id X := by
    rw [← cancel_mono (mappingSubcomplex X X).ι, Equiv.trans_apply,
      mappingVertexEquiv_ι, id_def, eHomEquiv_id]
    rfl
  homEquiv_comp {X Y Z} f g := by
    rw [← cancel_mono (mappingSubcomplex X Z).ι]
    simp only [Category.assoc]
    change _ = _ ≫ _ ≫ Subcomplex.lift _ (range_comp_le X Y Z) ≫ _
    rw [Subcomplex.lift_ι, tensorHom_comp_tensorHom_assoc]
    simp only [Equiv.trans_apply]
    rw [mappingVertexEquiv_ι, mappingVertexEquiv_ι, mappingVertexEquiv_ι, comp_def,
      eHomEquiv_comp]

instance (X Y : WideSubcategory P) [KanComplex (sHom X.obj Y.obj)] :
    KanComplex (sHom X Y) :=
  fullEnhancedSubcategory.kanComplex _

variable (P) in
/-- The inclusion of the wide subcategory as a simplicial functor. -/
noncomputable abbrev simplicialInclusion : EnrichedFunctor SSet.{v} (WideSubcategory P) C where
  obj X := X.obj
  map X Y := (mappingSubcomplex X Y).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

@[reassoc (attr := simp)]
lemma eHomEquiv_ι {X Y : WideSubcategory P} (f : X ⟶ Y) :
    eHomEquiv SSet f ≫ (simplicialInclusion P).map X Y = eHomEquiv SSet f.hom :=
  mappingVertexEquiv_ι f

lemma sHom_eq (X Y : WideSubcategory P) :
    sHom X Y = (mappingSubcomplex X Y : SSet) :=
  rfl

instance (X Y : WideSubcategory P) : Mono ((simplicialInclusion P).map X Y) :=
  inferInstanceAs (Mono (mappingSubcomplex X Y).ι)

end CategoryTheory.WideSubcategory
