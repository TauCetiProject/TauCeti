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

Using the biproduct relations of `SplitK0`, `Set.prodK0Relations` combines two
presentations by inserting a zero object in the other coordinate and imposing the biproduct
relations of the product category. When the factor presentations already impose their biproduct
relations, `PresentedK0.prodEquiv` identifies the resulting group with the product of the
factor groups.
-/

public section

namespace TauCeti.PresentedK0

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]
  [HasZeroMorphisms C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [EssentiallySmall.{w'} D]
  [HasZeroMorphisms D] [HasZeroObject D] [HasBinaryBiproducts D]

variable (R : Set (FreeAddCommGroup (ObjectCode.{w} C)))
  (S : Set (FreeAddCommGroup (ObjectCode.{w'} D)))

/-- The biproduct relations of `C × D` together with the images of the factor relations under
`X ↦ (X, 0)` and `Y ↦ (0, Y)`. -/
noncomputable def _root_.Set.prodK0Relations :
    Set (FreeAddCommGroup (ObjectCode.{max w w'} (C × D))) :=
  splitRelations (C × D) ∪
    (freeMap (CategoryTheory.Prod.sectL C (0 : D)) '' R ∪
      freeMap (CategoryTheory.Prod.sectR (0 : C) D) '' S)

/-- The zero object has zero class when the relations contain the split relations. -/
lemma of_zero_of_splitRelations_subset_closure {R : Set (FreeAddCommGroup (ObjectCode.{w} C))}
    (hR : splitRelations C ⊆ AddSubgroup.closure R) :
    (of (0 : C) : PresentedK0 R) = 0 := by
  simpa only [SplitK0.ofLE_of, map_zero] using congrArg (SplitK0.ofLE hR) SplitK0.of_zero

variable {R S}

/-- A product relation is a biproduct relation or comes from one of the zero sections. -/
@[simp] lemma _root_.Set.mem_prodK0Relations_iff
    {r : FreeAddCommGroup (ObjectCode.{max w w'} (C × D))} :
    r ∈ Set.prodK0Relations R S ↔ r ∈ splitRelations (C × D) ∨
      r ∈ freeMap (CategoryTheory.Prod.sectL C (0 : D)) '' R ∨
      r ∈ freeMap (CategoryTheory.Prod.sectR (0 : C) D) '' S :=
  Iff.rfl

/-- A functor that preserves binary products respects the product presentation if the
target kills its split relations and both restrictions along the zero sections descend. -/
lemma _root_.CategoryTheory.Functor.freeMap_prodK0Relations_mem_closure
    {E : Type*} [Category* E] [EssentiallySmall E] [HasZeroMorphisms E] [HasBinaryBiproducts E]
    {T : Set (FreeAddCommGroup (ObjectCode E))}
    (F : C × D ⥤ E) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (hT : splitRelations E ⊆ AddSubgroup.closure T)
    (gC : PresentedK0 R →+ PresentedK0 T) (gD : PresentedK0 S →+ PresentedK0 T)
    (hC : ∀ X : C, gC (of X) = of (F.obj (X, 0)))
    (hD : ∀ Y : D, gD (of Y) = of (F.obj (0, Y)))
    {r : FreeAddCommGroup (ObjectCode.{max w w'} (C × D))}
    (hr : r ∈ Set.prodK0Relations R S) : freeMap F r ∈ AddSubgroup.closure T := by
  rcases Set.mem_prodK0Relations_iff.mp hr with hsplit | (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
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

/-- If both factor presentations impose their biproduct relations, the presentation
`Set.prodK0Relations R S` gives the product of their presented Grothendieck groups. -/
noncomputable def prodEquiv (hR : splitRelations C ⊆ AddSubgroup.closure R)
    (hS : splitRelations D ⊆ AddSubgroup.closure S) :
    PresentedK0 (Set.prodK0Relations R S) ≃+ PresentedK0 R × PresentedK0 S :=
  have hzC := of_zero_of_splitRelations_subset_closure hR
  have hzD := of_zero_of_splitRelations_subset_closure hS
  let fst : PresentedK0 (Set.prodK0Relations R S) →+ PresentedK0 R :=
    map (CategoryTheory.Prod.fst C D) fun _ hr =>
      Functor.freeMap_prodK0Relations_mem_closure _ hR (AddMonoidHom.id _) 0
        (fun _ => rfl) (fun _ => hzC.symm) hr
  let snd : PresentedK0 (Set.prodK0Relations R S) →+ PresentedK0 S :=
    map (CategoryTheory.Prod.snd C D) fun _ hr =>
      Functor.freeMap_prodK0Relations_mem_closure _ hS 0 (AddMonoidHom.id _)
        (fun _ => hzD.symm) (fun _ => rfl) hr
  let inl : PresentedK0 R →+ PresentedK0 (Set.prodK0Relations R S) :=
    map (CategoryTheory.Prod.sectL C (0 : D)) fun r hr =>
      AddSubgroup.subset_closure (Set.mem_prodK0Relations_iff.mpr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))
  let inr : PresentedK0 S →+ PresentedK0 (Set.prodK0Relations R S) :=
    map (CategoryTheory.Prod.sectR (0 : C) D) fun r hr =>
      AddSubgroup.subset_closure (Set.mem_prodK0Relations_iff.mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))
  AddEquiv.ofProdCoprod fst snd inl inr
    (by
      apply hom_ext
      intro X
      have hsplit : splitRelations (C × D) ⊆ AddSubgroup.closure (Set.prodK0Relations R S) :=
        fun r hr => AddSubgroup.subset_closure (Set.mem_prodK0Relations_iff.mpr (Or.inl hr))
      have h := congrArg (SplitK0.ofLE hsplit) (SplitK0.of_biprod (X.1, 0) (0, X.2))
      simp only [map_add, SplitK0.ofLE_of, of_congr (prod.biprodComponentsIso X)] at h
      simpa [fst, snd, inl, inr] using h.symm)
    (by apply hom_ext; simp [fst, inl])
    (by apply hom_ext; simp [fst, inr, hzC])
    (by apply hom_ext; simp [snd, inl, hzD])
    (by apply hom_ext; simp [snd, inr])

/-- On a free-group representative, `prodEquiv` is induced by the two projection functors. -/
@[simp]
lemma prodEquiv_apply_mk (hR : splitRelations C ⊆ AddSubgroup.closure R)
    (hS : splitRelations D ⊆ AddSubgroup.closure S)
    (r : FreeAddCommGroup (ObjectCode.{max w w'} (C × D))) :
    prodEquiv hR hS (mk r) =
      (mk (freeMap (CategoryTheory.Prod.fst C D) r),
       mk (freeMap (CategoryTheory.Prod.snd C D) r)) := by
  rw [prodEquiv, AddEquiv.ofProdCoprod_apply]
  simp only [map_mk]

/-- The equivalence `prodEquiv` sends the class of a pair to the pair of its classes. -/
@[simp]
lemma prodEquiv_of (hR : splitRelations C ⊆ AddSubgroup.closure R)
    (hS : splitRelations D ⊆ AddSubgroup.closure S) (X : C × D) :
    prodEquiv hR hS (of X) = (of X.1, of X.2) := by
  simp only [← mk_freeOf, prodEquiv_apply_mk, freeMap_freeOf,
    CategoryTheory.Prod.fst_obj, CategoryTheory.Prod.snd_obj]

/-- The inverse of `prodEquiv` sends a pair of object classes to the class of the pair. -/
@[simp]
lemma prodEquiv_symm_of (hR : splitRelations C ⊆ AddSubgroup.closure R)
    (hS : splitRelations D ⊆ AddSubgroup.closure S) (X : C) (Y : D) :
    (prodEquiv hR hS).symm (of X, of Y) = of (X, Y) := by
  apply (prodEquiv hR hS).injective
  simp only [AddEquiv.apply_symm_apply, prodEquiv_of]

end TauCeti.PresentedK0
