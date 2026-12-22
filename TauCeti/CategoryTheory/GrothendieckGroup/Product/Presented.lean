/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Prod
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.CategoryTheory.Products.Preadditive

/-!
# Products of presented Grothendieck groups

Using the biproduct relations of `SplitK0`, `PresentedK0.prodRelations` combines two
presentations by inserting a zero object in the other coordinate and imposing the biproduct
relations of the product category. When the factor presentations already impose their biproduct
relations, `PresentedK0.prodEquiv` identifies the resulting group with the product of the
factor groups.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]
  [HasZeroMorphisms C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [EssentiallySmall.{w'} D]
  [HasZeroMorphisms D] [HasZeroObject D] [HasBinaryBiproducts D]

/-- Applying a homomorphism from split `K₀` to a pair gives the sum of its values on the two
zero-padded components. -/
lemma SplitK0.apply_of_eq_add_of_components {G : Type*} [AddZero G]
    (f : SplitK0 (C × D) →+ G) (X : C × D) :
    f (SplitK0.of X) = f (SplitK0.of (X.1, 0)) + f (SplitK0.of (0, X.2)) := by
  rw [← SplitK0.of_congr (prod.biprodComponentsIso X), SplitK0.of_biprod, map_add]

namespace PresentedK0

variable (R : Set (FreeAddCommGroup (ObjectCode.{w} C)))
  (S : Set (FreeAddCommGroup (ObjectCode.{w'} D)))

/-- The biproduct relations of `C × D` together with the images of the factor relations under
`X ↦ (X, 0)` and `Y ↦ (0, Y)`. -/
noncomputable def prodRelations : Set (FreeAddCommGroup (ObjectCode.{max w w'} (C × D))) :=
  splitRelations (C × D) ∪
    (freeMap (CategoryTheory.Prod.sectL C (0 : D)) '' R ∪
      freeMap (CategoryTheory.Prod.sectR (0 : C) D) '' S)

variable {R S}

/-- A product relation is a biproduct relation or comes from one of the zero sections. -/
@[simp] lemma mem_prodRelations_iff
    {r : FreeAddCommGroup (ObjectCode.{max w w'} (C × D))} :
    r ∈ prodRelations R S ↔ r ∈ splitRelations (C × D) ∨
      r ∈ freeMap (CategoryTheory.Prod.sectL C (0 : D)) '' R ∨
      r ∈ freeMap (CategoryTheory.Prod.sectR (0 : C) D) '' S :=
  Iff.rfl

/-- The product presentation imposes the split relations of the product category. -/
lemma splitRelations_subset_closure_prodRelations :
    splitRelations (C × D) ⊆ AddSubgroup.closure (prodRelations R S) :=
  fun _ hr => AddSubgroup.subset_closure (mem_prodRelations_iff.2 (Or.inl hr))

/-- The left zero section sends left relations into the product relation subgroup. -/
lemma freeMap_sectL_mem_closure_prodRelations {r : FreeAddCommGroup (ObjectCode.{w} C)}
    (hr : r ∈ R) :
    freeMap (CategoryTheory.Prod.sectL C (0 : D)) r ∈
      AddSubgroup.closure (prodRelations R S) :=
  AddSubgroup.subset_closure (mem_prodRelations_iff.2 (Or.inr (Or.inl ⟨r, hr, rfl⟩)))

/-- The right zero section sends right relations into the product relation subgroup. -/
lemma freeMap_sectR_mem_closure_prodRelations {r : FreeAddCommGroup (ObjectCode.{w'} D)}
    (hr : r ∈ S) :
    freeMap (CategoryTheory.Prod.sectR (0 : C) D) r ∈
      AddSubgroup.closure (prodRelations R S) :=
  AddSubgroup.subset_closure (mem_prodRelations_iff.2 (Or.inr (Or.inr ⟨r, hr, rfl⟩)))

/-- In a product presentation imposing the split relations, the class of a pair is the sum
of the classes of its two zero-padded components. -/
lemma of_eq_of_components
    {T : Set (FreeAddCommGroup (ObjectCode.{max w w'} (C × D)))}
    (hT : splitRelations (C × D) ⊆ AddSubgroup.closure T) (X : C × D) :
    (of X : PresentedK0 T) = of (X.1, 0) + of (0, X.2) := by
  simpa only [SplitK0.ofLE_of] using SplitK0.apply_of_eq_add_of_components (SplitK0.ofLE hT) X

/-- A functor that preserves binary products respects the product presentation if the
target kills its split relations and both restrictions along the zero sections descend. -/
lemma _root_.CategoryTheory.Functor.freeMap_prodRelations_mem_closure
    {E : Type*} [Category* E] [EssentiallySmall E] [HasZeroMorphisms E] [HasBinaryBiproducts E]
    {T : Set (FreeAddCommGroup (ObjectCode E))}
    (F : C × D ⥤ E) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (hT : splitRelations E ⊆ AddSubgroup.closure T)
    (gC : PresentedK0 R →+ PresentedK0 T) (gD : PresentedK0 S →+ PresentedK0 T)
    (hC : ∀ X : C, gC (of X) = of (F.obj (X, 0)))
    (hD : ∀ Y : D, gD (of Y) = of (F.obj (0, Y)))
    {r : FreeAddCommGroup (ObjectCode.{max w w'} (C × D))}
    (hr : r ∈ prodRelations R S) : freeMap F r ∈ AddSubgroup.closure T := by
  rcases mem_prodRelations_iff.mp hr with hsplit | (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · obtain ⟨X, Y, rfl⟩ := mem_splitRelations_iff.1 hsplit
    let e : F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y :=
      F.mapIso (biprod.isoProd X Y) ≪≫ PreservesLimitPair.iso F X Y ≪≫
        (biprod.isoProd (F.obj X) (F.obj Y)).symm
    rw [F.freeMap_splitRelation_of_iso e]
    exact hT (splitRelation_mem_splitRelations _ _)
  · rw [← AddMonoidHom.comp_apply, ← freeMap_comp]
    exact (CategoryTheory.Prod.sectL C (0 : D) ⋙ F).freeMap_mem_closure_of_hom gC hC ha
  · rw [← AddMonoidHom.comp_apply, ← freeMap_comp]
    exact (CategoryTheory.Prod.sectR (0 : C) D ⋙ F).freeMap_mem_closure_of_hom gD hD hb

/-- The first projection sends product relations into the left relation subgroup. -/
lemma freeMap_fst_mem_closure (hR : splitRelations C ⊆ AddSubgroup.closure R)
    {r : FreeAddCommGroup (ObjectCode.{max w w'} (C × D))} (hr : r ∈ prodRelations R S) :
    freeMap (CategoryTheory.Prod.fst C D) r ∈ AddSubgroup.closure R :=
  Functor.freeMap_prodRelations_mem_closure _ hR (AddMonoidHom.id _) 0
    (fun _ => rfl) (fun _ => (of_zero_of_splitRelations_subset_closure hR).symm) hr

/-- The second projection sends product relations into the right relation subgroup. -/
lemma freeMap_snd_mem_closure (hS : splitRelations D ⊆ AddSubgroup.closure S)
    {r : FreeAddCommGroup (ObjectCode.{max w w'} (C × D))} (hr : r ∈ prodRelations R S) :
    freeMap (CategoryTheory.Prod.snd C D) r ∈ AddSubgroup.closure S :=
  Functor.freeMap_prodRelations_mem_closure _ hS 0 (AddMonoidHom.id _)
    (fun _ => (of_zero_of_splitRelations_subset_closure hS).symm) (fun _ => rfl) hr

/-- If both factor presentations impose their biproduct relations, the presentation
`prodRelations R S` gives the product of their presented Grothendieck groups. -/
noncomputable def prodEquiv (hR : splitRelations C ⊆ AddSubgroup.closure R)
    (hS : splitRelations D ⊆ AddSubgroup.closure S) :
    PresentedK0 (prodRelations R S) ≃+ PresentedK0 R × PresentedK0 S :=
  AddEquiv.ofProdCoprodOfGenerators closure_range_of closure_range_of closure_range_of
    (of_eq_of_components splitRelations_subset_closure_prodRelations)
    (map (CategoryTheory.Prod.fst C D) fun _ => freeMap_fst_mem_closure hR)
    (map (CategoryTheory.Prod.snd C D) fun _ => freeMap_snd_mem_closure hS)
    (map (CategoryTheory.Prod.sectL C (0 : D)) fun _ hr =>
      freeMap_sectL_mem_closure_prodRelations hr)
    (map (CategoryTheory.Prod.sectR (0 : C) D) fun _ hr =>
      freeMap_sectR_mem_closure_prodRelations hr)
    (fun X => by simp only [map_of, CategoryTheory.Prod.fst_obj])
    (fun X => by simp only [map_of, CategoryTheory.Prod.snd_obj])
    (fun X => by simp only [map_of, CategoryTheory.Prod.sectL_obj])
    (fun X => by simp only [map_of, CategoryTheory.Prod.sectR_obj])

/-- The forward map of `prodEquiv` is induced by the two projections. -/
@[simp]
lemma prodEquiv_apply (hR : splitRelations C ⊆ AddSubgroup.closure R)
    (hS : splitRelations D ⊆ AddSubgroup.closure S) (x : PresentedK0 (prodRelations R S)) :
    prodEquiv hR hS x =
      (map (CategoryTheory.Prod.fst C D) (fun _ => freeMap_fst_mem_closure hR) x,
       map (CategoryTheory.Prod.snd C D) (fun _ => freeMap_snd_mem_closure hS) x) :=
  AddEquiv.ofProdCoprodOfGenerators_apply ..

/-- The inverse of `prodEquiv` adds the two maps induced by the zero sections. -/
@[simp]
lemma prodEquiv_symm_apply (hR : splitRelations C ⊆ AddSubgroup.closure R)
    (hS : splitRelations D ⊆ AddSubgroup.closure S) (x : PresentedK0 R × PresentedK0 S) :
    (prodEquiv hR hS).symm x =
      map (CategoryTheory.Prod.sectL C (0 : D))
        (fun _ => freeMap_sectL_mem_closure_prodRelations) x.1 +
      map (CategoryTheory.Prod.sectR (0 : C) D)
        (fun _ => freeMap_sectR_mem_closure_prodRelations) x.2 :=
  AddEquiv.ofProdCoprodOfGenerators_symm_apply ..

/-- The product relations from two split presentations follow from the product's split relations. -/
lemma prodRelations_splitRelations_subset_closure :
    prodRelations (splitRelations C) (splitRelations D) ⊆
      AddSubgroup.closure (splitRelations (C × D)) := by
  intro r hr
  rcases mem_prodRelations_iff.mp hr with hr | (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · exact AddSubgroup.subset_closure hr
  · obtain ⟨X, Y, rfl⟩ := mem_splitRelations_iff.mp ha
    rw [Functor.freeMap_splitRelation_of_iso (CategoryTheory.Prod.sectL C (0 : D))
      ((Iso.refl (X ⊞ Y)).prod (isoBiprodZero (isZero_zero D)) ≪≫
        (prod.biprodIso (X, (0 : D)) (Y, (0 : D))).symm)]
    exact AddSubgroup.subset_closure (splitRelation_mem_splitRelations _ _)
  · obtain ⟨X, Y, rfl⟩ := mem_splitRelations_iff.mp hb
    rw [Functor.freeMap_splitRelation_of_iso (CategoryTheory.Prod.sectR (0 : C) D)
      ((isoBiprodZero (isZero_zero C)).prod (Iso.refl (X ⊞ Y)) ≪≫
        (prod.biprodIso ((0 : C), X) ((0 : C), Y)).symm)]
    exact AddSubgroup.subset_closure (splitRelation_mem_splitRelations _ _)

end PresentedK0

end TauCeti
