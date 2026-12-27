/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.InducedCategory
public import TauCeti.CategoryTheory.Monoidal.EqToHom
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Basic
public import TauCeti.CategoryTheory.Monoidal.Free.Word
public import TauCeti.CategoryTheory.Monoidal.ListTensor.Category

/-!
# The strict word model of a tensor signature

The objects of the free monoidal category on a tensor signature `S` are parenthesized tensor
expressions. The boundary of a planar diagram is instead a list of ports. This file constructs
the corresponding strict model `S.WordModel`: its objects are lists of generating objects, its
tensor product is concatenation, and its morphisms are the morphisms of the free monoidal category
between the right-associated tensor products of the two lists. Coupons with arbitrary ordered
source and target words, possibly empty, are therefore retained.

Erasing parentheses and units defines a functor from the parenthesized model to the word model.
It is strong monoidal with identity constraints, and inverse to evaluation of words.

## Main definitions and results

* `TauCeti.TensorSignature.WordModel`: the strict word model.
* `TauCeti.TensorSignature.normalizeWordIso`: the canonical isomorphism from a parenthesized
  expression to the right-associated tensor product of its list of ports.
* `TauCeti.TensorSignature.toWordModel`: normalization, as a strong monoidal functor.
* `TauCeti.TensorSignature.wordCoupon`: a generating coupon with its ordered port lists.
* `TauCeti.TensorSignature.wordModelEquiv`: the monoidal equivalence between the two models.
* `TauCeti.TensorSignature.eval_comp_toWordModel`: normalizing an evaluated word gives the word
  back, with equality of functors.

## References

* C. Kassel, *Quantum Groups*, §XI.5, for word-based strictification.
* A. Joyal and R. Street, *The Geometry of Tensor Calculus, I*, §1, for tensor schemes
  with word boundaries.
-/

public section

universe u v

open CategoryTheory MonoidalCategory

namespace TauCeti.TensorSignature

variable (S : TensorSignature.{u, v})

/-- The strict word model retains the morphisms of the free monoidal category
between the right-associated tensor products of boundary words. -/
abbrev WordModel := ListTensorCategory (FreeMonoidal.of (S := S))

/-- Interpret a parenthesized boundary as a word of ports. The body is exposed so that the
computed boundaries can be used as types of morphisms. -/
@[expose]
def boundaryWord (A : S.FreeMonoidal) : S.WordModel :=
  A.as.word

@[simp]
theorem boundaryWord_of (a : S.Obj) : S.boundaryWord (FreeMonoidal.of a) = [a] := (rfl)

@[simp]
theorem boundaryWord_tensorUnit : S.boundaryWord (𝟙_ S.FreeMonoidal) = [] := (rfl)

@[simp]
theorem boundaryWord_tensor (A B : S.FreeMonoidal) :
    S.boundaryWord (A ⊗ B) = List.append (S.boundaryWord A) (S.boundaryWord B) := (rfl)

/-- The canonical isomorphism from a parenthesized boundary to the right-associated tensor
product of its word of ports. -/
noncomputable def normalizeWordIso (A : S.FreeMonoidal) :
    A ≅ (ListTensorCategory.eval FreeMonoidal.of).obj (S.boundaryWord A) :=
  (eqToIso (FreeMonoidal.projectObj_of A.as).symm) ≪≫
    FreeMonoidalCategory.projectObjIsoListTensor FreeMonoidal.of A.as

@[simp]
theorem normalizeWordIso_of (a : S.Obj) :
    S.normalizeWordIso (FreeMonoidal.of a) = (ρ_ (FreeMonoidal.of a)).symm := by
  -- Use the generator equation on the underlying formal expression.
  change eqToIso _ ≪≫
    FreeMonoidalCategory.projectObjIsoListTensor FreeMonoidal.of (.of a) = _
  rw [FreeMonoidalCategory.projectObjIsoListTensor_of]
  -- The transport is along a definitional equality, so it is the identity.
  exact Iso.refl_trans ((ρ_ (FreeMonoidal.of a : S.FreeMonoidal)).symm)

@[simp]
theorem normalizeWordIso_tensorUnit :
    S.normalizeWordIso (𝟙_ S.FreeMonoidal) = Iso.refl _ := by
  -- Use the unit equation on the underlying formal expression.
  change eqToIso _ ≪≫ FreeMonoidalCategory.projectObjIsoListTensor FreeMonoidal.of
    (𝟙_ (FreeMonoidalCategory S.Obj)) = _
  rw [FreeMonoidalCategory.projectObjIsoListTensor_tensorUnit]
  -- The transport is along a definitional equality, so it is the identity.
  exact Iso.refl_trans (Iso.refl (𝟙_ S.FreeMonoidal))

/-- The tensor boundary comparison first normalizes the factors and then concatenates them. -/
@[simp]
theorem normalizeWordIso_tensor (A B : S.FreeMonoidal) :
    S.normalizeWordIso (A ⊗ B) =
      (S.normalizeWordIso A ⊗ᵢ S.normalizeWordIso B) ≪≫
        (listTensorAppendIso FreeMonoidal.of (S.boundaryWord A) (S.boundaryWord B)).symm := by
  -- The underlying expression of a tensor is the tensor of its underlying expressions,
  -- and projectObj interprets that tensor componentwise by definition.
  have h :
      eqToIso (FreeMonoidal.projectObj_of (A ⊗ B).as).symm =
        eqToIso (FreeMonoidal.projectObj_of A.as).symm ⊗ᵢ
          eqToIso (FreeMonoidal.projectObj_of B.as).symm :=
    (eqToIso_tensorIso_eqToIso _ _).symm
  ext
  simp only [normalizeWordIso, h, Iso.trans_hom, tensorIso_hom]
  -- The generic tensor equation takes the tensor of formal expressions.
  change (_ ⊗ₘ _) ≫
    (FreeMonoidalCategory.projectObjIsoListTensor FreeMonoidal.of (A.as ⊗ B.as)).hom = _
  simp only [FreeMonoidalCategory.projectObjIsoListTensor_tensor, Iso.trans_hom, tensorIso_hom]
  simp only [boundaryWord, Iso.trans_hom]
  -- The interpretation of a tensor expression is a tensor product only by definition, so the
  -- interchange law is applied as a term.
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _))

/-- The normalization functor acts on a morphism by changing its two parenthesized boundaries
using `normalizeWordIso`. -/
@[expose]
noncomputable def toWordModel : S.FreeMonoidal ⥤ S.WordModel :=
  TauCeti.InducedCategory.retraction (listTensor FreeMonoidal.of) S.boundaryWord S.normalizeWordIso

@[simp]
theorem toWordModel_obj (A : S.FreeMonoidal) : S.toWordModel.obj A = S.boundaryWord A :=
  TauCeti.InducedCategory.retraction_obj _ _ _ A

@[simp]
theorem toWordModel_map_hom {A B : S.FreeMonoidal} (f : A ⟶ B) :
    (S.toWordModel.map f).hom = (S.normalizeWordIso A).inv ≫ f ≫ (S.normalizeWordIso B).hom :=
  TauCeti.InducedCategory.retraction_map_hom _ _ _ f

/-- A generating coupon with its ordered source and target words. Both boundaries may be
empty, in which case the coupon gives a scalar of the word model. -/
noncomputable def wordCoupon (g : S.Coupon) :
    S.boundaryWord ⟨S.src g⟩ ⟶ S.boundaryWord ⟨S.tgt g⟩ :=
  S.toWordModel.map (FreeMonoidal.coupon g)

/-- Normalization sends each generating coupon to the coupon with its word boundaries. -/
@[simp]
theorem toWordModel_map_coupon (g : S.Coupon) :
    S.toWordModel.map (FreeMonoidal.coupon g) = S.wordCoupon g := (rfl)

@[simp]
theorem wordCoupon_hom (g : S.Coupon) :
    (S.wordCoupon g).hom =
      (S.normalizeWordIso ⟨S.src g⟩).inv ≫ FreeMonoidal.coupon g ≫
        (S.normalizeWordIso ⟨S.tgt g⟩).hom := (rfl)

/-- The explicit equivalence evaluates words in one direction and normalizes parentheses
in the other direction. -/
@[expose]
noncomputable def wordModelEquiv : S.WordModel ≌ S.FreeMonoidal :=
  InducedCategory.retractionEquivalence (listTensor FreeMonoidal.of)
    S.boundaryWord S.normalizeWordIso

@[simp]
theorem wordModelEquiv_functor :
    S.wordModelEquiv.functor = ListTensorCategory.eval FreeMonoidal.of := (rfl)

@[simp]
theorem wordModelEquiv_inverse : S.wordModelEquiv.inverse = S.toWordModel := (rfl)

-- Index these instances on the functors. A transparent signature can reduce the word
-- object carrier to a concrete list type during lookup.
instance : Functor.Monoidal (C := no_index S.WordModel)
    S.wordModelEquiv.functor :=
  inferInstanceAs (ListTensorCategory.eval (FreeMonoidal.of (S := S))).Monoidal

noncomputable instance : Functor.Monoidal (D := no_index S.WordModel)
    S.toWordModel := S.wordModelEquiv.inverseMonoidal

noncomputable instance : Functor.Monoidal (D := no_index S.WordModel)
    S.wordModelEquiv.inverse := inferInstanceAs S.toWordModel.Monoidal

instance : S.wordModelEquiv.IsMonoidal := by
  infer_instance

/-- The comparison with the parenthesized category removes the normalization. In an
arbitrary monoidal target, applying a strong monoidal functor to this map gives the comparison
of evaluations by `CategoryTheory.Equivalence.invFunIdAssoc`. -/
@[simp]
theorem wordModelEquiv_counitIso_hom_app (A : S.FreeMonoidal) :
    S.wordModelEquiv.counitIso.hom.app A = (S.normalizeWordIso A).inv :=
  InducedCategory.retractionEquivalence_counitIso_hom_app _ _ _ A

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordModel_ε : ε S.toWordModel = 𝟙 _ := by
  apply InducedCategory.hom_ext
  have h := S.wordModelEquiv.functor_map_ε_inverse_comp_counitIso_hom_app
  -- Identify the equivalence functors and their instances with evaluation and normalization.
  change (ListTensorCategory.eval FreeMonoidal.of).map (ε S.toWordModel) ≫
    S.wordModelEquiv.counitIso.hom.app _ = η (ListTensorCategory.eval FreeMonoidal.of) at h
  rw [inducedFunctor_map, wordModelEquiv_counitIso_hom_app, ListTensorCategory.eval_η,
    normalizeWordIso_tensorUnit, Iso.refl_inv] at h
  -- The empty word evaluates to the unit by definition.
  exact (Category.comp_id _).symm.trans h

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordModel_μ (A B : S.FreeMonoidal) : μ S.toWordModel A B = 𝟙 _ := by
  apply InducedCategory.hom_ext
  have h := S.wordModelEquiv.functor_map_μ_inverse_comp_counitIso_hom_app_tensor A B
  -- Identify the equivalence functors and their instances with evaluation and normalization.
  change (ListTensorCategory.eval FreeMonoidal.of).map (μ S.toWordModel A B) ≫
    S.wordModelEquiv.counitIso.hom.app (A ⊗ B) =
      δ (ListTensorCategory.eval FreeMonoidal.of) (S.boundaryWord A) (S.boundaryWord B) ≫
        (S.wordModelEquiv.counitIso.hom.app A ⊗ₘ S.wordModelEquiv.counitIso.hom.app B) at h
  rw [inducedFunctor_map, wordModelEquiv_counitIso_hom_app, ListTensorCategory.eval_δ,
    wordModelEquiv_counitIso_hom_app, wordModelEquiv_counitIso_hom_app] at h
  have hinv : (S.normalizeWordIso (A ⊗ B)).inv =
      (listTensorAppendIso FreeMonoidal.of (S.boundaryWord A) (S.boundaryWord B)).hom ≫
        ((S.normalizeWordIso A).inv ⊗ₘ (S.normalizeWordIso B).inv) :=
    (congrArg Iso.inv (S.normalizeWordIso_tensor A B)).trans (by rw [Iso.trans_inv, Iso.symm_inv,
      tensorIso_inv])
  apply (cancel_mono (S.normalizeWordIso (A ⊗ B)).inv).mp
  -- The word of a tensor product is the concatenation of the words by definition.
  exact (h.trans hinv.symm).trans (Category.id_comp _).symm

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordModel_η : η S.toWordModel = 𝟙 _ := by
  simp only [← Functor.Monoidal.inv_ε, toWordModel_ε]
  -- Normalizing the parenthesized unit gives the empty word, the word-model unit.
  exact IsIso.inv_id

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordModel_δ (A B : S.FreeMonoidal) : δ S.toWordModel A B = 𝟙 _ := by
  simp only [← Functor.Monoidal.inv_μ, toWordModel_μ]
  -- Normalizing a tensor concatenates its two boundary words, the word-model tensor.
  exact IsIso.inv_id

private theorem FreeMonoidal.as_tensor {S : TensorSignature.{u, v}} (X Y : S.FreeMonoidal) :
    (X ⊗ Y).as = X.as ⊗ Y.as := rfl

/-- The formal expression underlying a right-associated tensor product is the right-associated
tensor product of the underlying expressions. -/
theorem FreeMonoidal.as_listTensor {S : TensorSignature.{u, v}} {A : Type*}
    (h : A → S.FreeMonoidal) (l : List A) :
    (listTensor h l).as = listTensor (fun a ↦ (h a).as) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [listTensor_cons, as_tensor, ih, listTensor_cons]

/-- Flattening the right-associated tensor of a boundary word recovers that word. -/
@[simp]
theorem boundaryWord_listTensor (l : S.WordModel) :
    S.boundaryWord (listTensor FreeMonoidal.of l) = l :=
  (congrArg FreeMonoidalCategory.word (FreeMonoidal.as_listTensor FreeMonoidal.of l)).trans
    (FreeMonoidalCategory.word_listTensor_of l)

/-- Normalization of a right-associated word is transport along its computed boundary. -/
@[simp]
theorem normalizeWordIso_listTensor (l : S.WordModel) :
    S.normalizeWordIso (listTensor FreeMonoidal.of l) =
      eqToIso (congrArg (listTensor FreeMonoidal.of) (S.boundaryWord_listTensor l).symm) := by
  have key (X : FreeMonoidalCategory S.Obj) (hX : X = listTensor FreeMonoidalCategory.of l) :
      ∃ h, FreeMonoidalCategory.projectObjIsoListTensor (FreeMonoidal.of (S := S)) X =
        eqToIso h := by
    subst hX
    exact ⟨_, FreeMonoidalCategory.projectObjIsoListTensor_listTensor_of _ l⟩
  obtain ⟨h, hh⟩ := key _ (FreeMonoidal.as_listTensor FreeMonoidal.of l)
  rw [normalizeWordIso, hh]
  exact eqToIso_trans _ _

/-- Evaluating a word and then normalizing it recovers the original word and morphism. -/
@[simp]
theorem eval_comp_toWordModel :
    ListTensorCategory.eval FreeMonoidal.of ⋙ S.toWordModel = 𝟭 S.WordModel :=
  TauCeti.InducedCategory.inducedFunctor_comp_retraction _ _ _
    S.boundaryWord_listTensor (fun l ↦ congrArg Iso.hom (S.normalizeWordIso_listTensor l))

@[simp]
theorem wordModelEquiv_counitIso_inv_app (A : S.FreeMonoidal) :
    S.wordModelEquiv.counitIso.inv.app A = (S.normalizeWordIso A).hom :=
  InducedCategory.retractionEquivalence_counitIso_inv_app _ _ _ A

@[simp]
theorem wordModelEquiv_unitIso_hom_app_hom (l : S.WordModel) :
    (S.wordModelEquiv.unitIso.hom.app l).hom =
      eqToHom (congrArg (listTensor FreeMonoidal.of) (S.boundaryWord_listTensor l).symm) :=
  (InducedCategory.retractionEquivalence_unitIso_hom_app_hom _ _ _ l).trans
    (congrArg Iso.hom (S.normalizeWordIso_listTensor l))

@[simp]
theorem wordModelEquiv_unitIso_inv_app_hom (l : S.WordModel) :
    (S.wordModelEquiv.unitIso.inv.app l).hom =
      eqToHom (congrArg (listTensor FreeMonoidal.of) (S.boundaryWord_listTensor l)) :=
  (InducedCategory.retractionEquivalence_unitIso_inv_app_hom _ _ _ l).trans
    (congrArg Iso.inv (S.normalizeWordIso_listTensor l))

end TauCeti.TensorSignature
