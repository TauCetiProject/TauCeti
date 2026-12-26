/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.ProjectObj
public import TauCeti.CategoryTheory.Monoidal.ListTensor.Category
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Flattening formal tensor expressions

Reading generators from left to right erases parentheses and units. The isomorphism
`projectObjIsoListTensor` compares the interpretation of the formal expression with the
ordered tensor product of its flattened word. Monoidal functors to a strict word category
whose constraints are equality transports send this comparison to an equality transport.
-/

public section

namespace CategoryTheory.FreeMonoidalCategory

open MonoidalCategory TauCeti

variable {C D : Type*} [Category* D] [MonoidalCategory D] {f g : C → D}

/-- Read the generators of a formal tensor expression from left to right, erasing units. -/
@[expose]
def word : FreeMonoidalCategory C → List C
  | .of a => [a]
  | .unit => []
  | .tensor X Y => word X ++ word Y

@[simp]
theorem word_of (a : C) : (of a).word = [a] := (rfl)

@[simp]
theorem word_tensorUnit : (𝟙_ (FreeMonoidalCategory C)).word = [] := (rfl)

@[simp]
theorem word_tensor (X Y : FreeMonoidalCategory C) : (X ⊗ Y).word = X.word ++ Y.word := (rfl)

/-- Flattening after substituting tensor expressions concatenates their words in order. -/
@[simp]
theorem word_projectObj {C' : Type*} (h : C → FreeMonoidalCategory C')
    (X : FreeMonoidalCategory C) :
    (projectObj h X).word = X.word.flatMap (fun a ↦ (h a).word) := by
  induction X with
  | of a => exact (List.append_nil _).symm
  | unit => rfl
  | tensor X Y ihX ihY =>
    -- Expose the tensor in the target of the object interpretation.
    change (projectObj h X ⊗ projectObj h Y).word = (X ⊗ Y).word.flatMap _
    rw [word_tensor, word_tensor, List.flatMap_append, ihX, ihY]

/-- The canonical isomorphism from the parenthesized interpretation of a tensor expression
to the right-associated tensor product of its generators. -/
def projectObjIsoListTensor (f : C → D) :
    ∀ X : FreeMonoidalCategory C, projectObj f X ≅ listTensor f X.word
  | .of a => (ρ_ (f a)).symm
  | .unit => Iso.refl _
  | .tensor X Y => (projectObjIsoListTensor f X ⊗ᵢ projectObjIsoListTensor f Y) ≪≫
      (listTensorAppendIso f X.word Y.word).symm

@[simp]
theorem projectObjIsoListTensor_of (f : C → D) (a : C) :
    projectObjIsoListTensor f (.of a) = (ρ_ (f a)).symm := (rfl)

@[simp]
theorem projectObjIsoListTensor_tensorUnit (f : C → D) :
    projectObjIsoListTensor f (𝟙_ (FreeMonoidalCategory C)) = Iso.refl (𝟙_ D) := (rfl)

/-- The tensor comparison normalizes its factors and then concatenates their words. -/
@[simp]
theorem projectObjIsoListTensor_tensor (f : C → D) (X Y : FreeMonoidalCategory C) :
    projectObjIsoListTensor f (X ⊗ Y) =
      (projectObjIsoListTensor f X ⊗ᵢ projectObjIsoListTensor f Y) ≪≫
        (listTensorAppendIso f X.word Y.word).symm := (rfl)

/-- Flattening the interpreted expression commutes with changing the generator interpretations
by isomorphisms. -/
@[reassoc]
theorem projectObjIsoListTensor_hom_naturality (e : ∀ a, f a ≅ g a)
    (X : FreeMonoidalCategory C) :
    (projectObjIso e X).hom ≫ (projectObjIsoListTensor g X).hom =
      (projectObjIsoListTensor f X).hom ≫ (listTensorMapIso e X.word).hom := by
  induction X with
  | of a =>
    -- Make the singleton word explicit in the target of the induction step.
    change (projectObjIso e (.of a)).hom ≫ (projectObjIsoListTensor g (.of a)).hom =
      _ ≫ (listTensorMapIso e [a]).hom
    simp only [projectObjIso_of, projectObjIsoListTensor_of, Iso.symm_hom, listTensor_cons,
      listTensor_nil, listTensorMapIso_cons, listTensorMapIso_nil, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, whiskerRight_id]
    exact (Iso.inv_hom_id_assoc _ _).symm
  | unit =>
    -- Use the monoidal unit notation of the computation lemmas.
    change (projectObjIso e (𝟙_ _)).hom ≫ (projectObjIsoListTensor g (𝟙_ _)).hom =
      (projectObjIsoListTensor f (𝟙_ _)).hom ≫ (listTensorMapIso e []).hom
    simp only [projectObjIso_tensorUnit, projectObjIsoListTensor_tensorUnit, listTensorMapIso_nil,
      Iso.refl_hom]
    rfl
  | tensor X Y ihX ihY =>
    -- Expose the tensor notation and the concatenated word for the computation lemmas.
    change (projectObjIso e (X ⊗ Y)).hom ≫ (projectObjIsoListTensor g (X ⊗ Y)).hom =
      (projectObjIsoListTensor f (X ⊗ Y)).hom ≫ (listTensorMapIso e (X.word ++ Y.word)).hom
    rw [projectObjIso_tensor, projectObjIsoListTensor_tensor, projectObjIsoListTensor_tensor]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom]
    -- Expose the interpreted tensor so the compositions have the same intermediate objects.
    dsimp only [projectObj, word, tensorObj]
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, ihX, ihY,
      ← tensorHom_comp_tensorHom_assoc]
    simp only [listTensorMapIso_hom]
    congr 1
    apply ((listTensorAppendIso f X.word Y.word).eq_inv_comp).mpr
    rw [← Category.assoc, (listTensorAppendIso g X.word Y.word).comp_inv_eq]
    exact (listTensorAppendIso_hom_naturality (fun i ↦ (e i).hom) X.word Y.word).symm

/-- Flattening is natural in a family of isomorphisms between generator interpretations. -/
theorem projectObjIsoListTensor_naturality (e : ∀ a, f a ≅ g a) (X : FreeMonoidalCategory C) :
    projectObjIso e X ≪≫ projectObjIsoListTensor g X =
      projectObjIsoListTensor f X ≪≫ listTensorMapIso e X.word :=
  Iso.ext (projectObjIsoListTensor_hom_naturality e X)

end CategoryTheory.FreeMonoidalCategory

namespace CategoryTheory.Functor

open FreeMonoidalCategory MonoidalCategory TauCeti

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A monoidal functor into a word category sends the flattening comparison to an equality
transport if its tensorator and oplax unit are equality transports. -/
theorem exists_map_projectObjIsoListTensor_hom_eq_eqToHom
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {ι κ : Type*} {f : ι → C} {Y : κ → D}
    (F : C ⥤ ListTensorCategory Y) [F.Monoidal]
    (hμ : ∀ A B, ∃ h, μ F A B = eqToHom h) (hη : ∃ h, η F = eqToHom h)
    (X : FreeMonoidalCategory ι) :
    ∃ h, F.map (projectObjIsoListTensor f X).hom = eqToHom h := by
  have hδ (A B : C) : ∃ h, δ F A B = eqToHom h := by
    obtain ⟨h, e⟩ := hμ A B
    exact ⟨h.symm, by simp only [← Functor.Monoidal.inv_μ, e, inv_eqToHom]⟩
  have hε : ∃ h, ε F = eqToHom h := by
    obtain ⟨h, e⟩ := hη
    exact ⟨h.symm, by simp only [← Functor.Monoidal.inv_η, e, inv_eqToHom]⟩
  induction X with
  | of a =>
    rw [projectObjIsoListTensor_of, Iso.symm_hom]
    -- The singleton evaluates to the generator tensored with the unit.
    change ∃ h, F.map (Y := f a ⊗ 𝟙_ C) (ρ_ (f a)).inv = eqToHom h
    rw [Functor.Monoidal.map_rightUnitor_inv F]
    obtain ⟨_, hε⟩ := hε
    obtain ⟨_, hμ⟩ := hμ (f a) (𝟙_ C)
    conv =>
      enter [1, h, 1]
      simp only [hε, hμ, whiskerLeft_eqToHom, ListTensorCategory.rightUnitor_eq_eqToIso,
        eqToIso.inv, eqToHom_trans]
    exact ⟨_, rfl⟩
  | unit =>
    -- Use the monoidal unit notation of the computation lemma.
    change ∃ h, F.map (projectObjIsoListTensor f (𝟙_ (FreeMonoidalCategory ι))).hom = eqToHom h
    rw [projectObjIsoListTensor_tensorUnit, Iso.refl_hom]
    exact ⟨rfl, (F.map_id _).trans (eqToHom_refl _ _).symm⟩
  | tensor X Y ihX ihY =>
    -- Use the tensor notation of the computation lemma.
    change ∃ h, F.map (projectObjIsoListTensor f (X ⊗ Y)).hom = eqToHom h
    obtain ⟨_, hx⟩ := ihX
    obtain ⟨_, hy⟩ := ihY
    obtain ⟨_, happ⟩ := F.exists_map_listTensorAppendIso_inv_eq_eqToHom (X := f)
      hμ hη X.word Y.word
    obtain ⟨_, hμ⟩ := hμ (listTensor f X.word) (listTensor f Y.word)
    obtain ⟨_, hδ⟩ := hδ (projectObj f X) (projectObj f Y)
    rw [projectObjIsoListTensor_tensor, Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
    -- Expose the interpreted tensor and the concatenated word as the endpoints.
    change ∃ h, F.map (X := projectObj f X ⊗ projectObj f Y)
      (Y := listTensor f (X.word ++ Y.word))
      (((projectObjIsoListTensor f X).hom ⊗ₘ (projectObjIsoListTensor f Y).hom) ≫
        (listTensorAppendIso f X.word Y.word).inv) = eqToHom h
    rw [F.map_comp, Functor.Monoidal.map_tensor F]
    conv =>
      enter [1, h, 1]
      simp only [hμ, hδ, hx, hy, happ, eqToHom_tensorHom_eqToHom, eqToHom_trans]
    exact ⟨_, rfl⟩

end CategoryTheory.Functor
