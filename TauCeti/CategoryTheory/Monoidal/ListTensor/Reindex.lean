/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.ListTensor
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Reindexing ordered tensor products

An ordered tensor of isomorphisms may use a different indexing family at its two ends.
The comparison respects changes of the isomorphisms and splitting at a concatenation.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type w} {κ : Type w'}

/-- Mapping the indices of a list tensor is equivalent to precomposing its family. -/
lemma listTensor_map (Y : κ → C) (p : ι → κ) (l : List ι) :
    listTensor (Y ∘ p) l = listTensor Y (l.map p) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (Y (p a) ⊗ ·) ih

/-- Tensor a family of isomorphisms whose targets are indexed by a mapped list. -/
def listTensorMapIsoReindex {X : ι → C} {Y : κ → C} (p : ι → κ)
    (e : ∀ i, X i ≅ Y (p i)) (l : List ι) : listTensor X l ≅ listTensor Y (l.map p) :=
  listTensorMapIso e l ≪≫ eqToIso (listTensor_map Y p l)

/-- The reindexed tensor of isomorphisms uses a tensor over the original indices and a transport. -/
lemma listTensorMapIsoReindex_def {X : ι → C} {Y : κ → C} (p : ι → κ)
    (e : ∀ i, X i ≅ Y (p i)) (l : List ι) :
    listTensorMapIsoReindex p e l = listTensorMapIso e l ≪≫ eqToIso (listTensor_map Y p l) :=
  (rfl)

/-- Reindexing the empty tensor acts by the identity on the unit. -/
@[simp]
lemma listTensorMapIsoReindex_nil {X : ι → C} {Y : κ → C} (p : ι → κ)
    (e : ∀ i, X i ≅ Y (p i)) : listTensorMapIsoReindex p e [] = Iso.refl (𝟙_ C) := by
  simp [listTensorMapIsoReindex_def]

/-- Reindexing a cons tensors the first comparison with the comparison on the tail. -/
@[simp]
lemma listTensorMapIsoReindex_cons {X : ι → C} {Y : κ → C} (p : ι → κ)
    (e : ∀ i, X i ≅ Y (p i)) (a : ι) (l : List ι) :
    listTensorMapIsoReindex p e (a :: l) = e a ⊗ᵢ listTensorMapIsoReindex p e l := by
  simp only [listTensorMapIsoReindex_def, listTensorMapIso_cons]
  have h : eqToIso (listTensor_map Y p (a :: l)) =
      Iso.refl (Y (p a)) ⊗ᵢ eqToIso (listTensor_map Y p l) := by
    rw [← eqToIso_refl (rfl : Y (p a) = Y (p a)), eqToIso_tensorIso_eqToIso]
  rw [h]
  apply Iso.ext
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, tensorHom_comp_tensorHom,
    Category.comp_id]

/-- Naturality of the reindexed tensor only needs the pointwise squares on the source list `l`. -/
@[reassoc]
lemma listTensorMapIsoReindex_hom_naturality {X X' : ι → C} {Y Y' : κ → C} (p : ι → κ)
    (e : ∀ i, X i ≅ Y (p i)) (e' : ∀ i, X' i ≅ Y' (p i))
    (f : ∀ i, X i ⟶ X' i) (g : ∀ j, Y j ⟶ Y' j) (l : List ι)
    (h : ∀ i ∈ l, (e i).hom ≫ g (p i) = f i ≫ (e' i).hom) :
    (listTensorMapIsoReindex p e l).hom ≫ listTensorMap g (l.map p) =
      listTensorMap f l ≫ (listTensorMapIsoReindex p e' l).hom := by
  induction l with
  | nil =>
    -- Reduce the mapped list definitionally because it also indexes the comparison isomorphisms.
    change _ ≫ listTensorMap g [] = _
    simp
  | cons a l ih =>
    -- Reduce the mapped cons definitionally for the same dependent types.
    change _ ≫ listTensorMap g (p a :: l.map p) = _
    simpa only [listTensorMap_cons, listTensorMapIsoReindex_cons,
      tensorIso_hom, ← tensorHom_comp_tensorHom] using
      congrArg₂ (fun s t ↦ s ⊗ₘ t) (h a List.mem_cons_self)
        (ih fun i hi ↦ h i (List.mem_cons_of_mem a hi))

/-- Splitting a concatenation commutes with mapping the indices of the tensor factors. -/
lemma listTensorAppendIso_map (Y : κ → C) (p : ι → κ) (l m : List ι) :
    eqToIso (listTensor_map Y p (l ++ m)) ≪≫
        eqToIso (congrArg (listTensor Y) (List.map_append (f := p) (l₁ := l) (l₂ := m))) ≪≫
        listTensorAppendIso Y (l.map p) (m.map p) =
      listTensorAppendIso (Y ∘ p) l m ≪≫
        (eqToIso (listTensor_map Y p l) ⊗ᵢ eqToIso (listTensor_map Y p m)) := by
  apply Iso.ext
  induction l with
  | nil =>
    dsimp only [List.nil_append, List.map]
    simp [leftUnitor_inv_naturality]
  | cons a l ih =>
    dsimp only [List.cons_append, List.map, Function.comp_apply]
    simp only [listTensorAppendIso_cons, Iso.trans_hom, eqToIso.hom, tensorIso_hom,
      whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] at ih ⊢
    have h := congrArg (Y (p a) ◁ ·) ih
    simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom] at h
    have hcons : eqToHom (listTensor_map Y p (a :: l)) =
        𝟙 (Y (p a)) ⊗ₘ eqToHom (listTensor_map Y p l) := by
      rw [id_tensorHom, whiskerLeft_eqToHom]
    rw [reassoc_of% h, hcons, ← associator_inv_naturality]
    simp only [id_tensorHom, Function.comp_apply]

/-- Splitting a concatenation commutes with a tensor of reindexed isomorphisms. -/
lemma listTensorMapIsoReindex_trans_listTensorAppendIso {X : ι → C} {Y : κ → C} (p : ι → κ)
    (e : ∀ i, X i ≅ Y (p i)) (l m : List ι) :
    listTensorMapIsoReindex p e (l ++ m) ≪≫
        eqToIso (congrArg (listTensor Y) (List.map_append (f := p) (l₁ := l) (l₂ := m))) ≪≫
        listTensorAppendIso Y (l.map p) (m.map p) =
      listTensorAppendIso X l m ≪≫
        (listTensorMapIsoReindex p e l ⊗ᵢ listTensorMapIsoReindex p e m) := by
  have h : listTensorMapIso e (l ++ m) ≪≫ listTensorAppendIso (Y ∘ p) l m =
      listTensorAppendIso X l m ≪≫ (listTensorMapIso e l ⊗ᵢ listTensorMapIso e m) := by
    apply Iso.ext
    simpa only [Iso.trans_hom, tensorIso_hom, listTensorMapIso_hom] using
      listTensorAppendIso_hom_naturality (Y := Y ∘ p) (fun i ↦ (e i).hom) l m
  simp only [listTensorMapIsoReindex_def, Iso.trans_assoc]
  rw [listTensorAppendIso_map, ← Iso.trans_assoc, h, Iso.trans_assoc]
  apply Iso.ext
  simp only [Iso.trans_hom, tensorIso_hom, tensorHom_comp_tensorHom]

end TauCeti
