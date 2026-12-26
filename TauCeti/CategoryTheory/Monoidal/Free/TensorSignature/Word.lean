/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.InducedCategory
public import TauCeti.CategoryTheory.Monoidal.EqToHom
public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Substitution
public import TauCeti.CategoryTheory.Monoidal.Free.Word
public import TauCeti.CategoryTheory.Monoidal.ListTensor.Category
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The strict word model of a tensor signature

Flattening the boundaries of a morphism in the free monoidal category gives a morphism between
words of ports, with the same coupon content. Concatenation is the tensor on boundaries.
This gives ordered port lists for planar diagram boundaries while retaining arbitrary coupon
morphisms. The comparison with the parenthesized model is a strong monoidal equivalence.
Substitution induces a strong monoidal functor between word models, concatenating replacement
words by `List.flatMap`. It commutes with evaluation up to monoidal natural isomorphism.

## References

* C. Kassel, *Quantum Groups*, §XI.5, for word-based strictification.
* A. Joyal and R. Street, *The Geometry of Tensor Calculus, I*, §1, for tensor schemes
  with word boundaries.
-/

public section

universe u v u' v'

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
  exact Iso.refl_trans ((ρ_ (FreeMonoidal.of a : S.FreeMonoidal)).symm)

@[simp]
theorem normalizeWordIso_tensorUnit :
    S.normalizeWordIso (𝟙_ S.FreeMonoidal) = Iso.refl _ := by
  -- Use the unit equation on the underlying formal expression.
  change eqToIso _ ≪≫ FreeMonoidalCategory.projectObjIsoListTensor FreeMonoidal.of
    (𝟙_ (FreeMonoidalCategory S.Obj)) = _
  rw [FreeMonoidalCategory.projectObjIsoListTensor_tensorUnit]
  exact Iso.refl_trans (Iso.refl (𝟙_ S.FreeMonoidal))

/-- The tensor boundary comparison first normalizes the factors and then concatenates them. -/
@[simp]
theorem normalizeWordIso_tensor (A B : S.FreeMonoidal) :
    S.normalizeWordIso (A ⊗ B) =
      (S.normalizeWordIso A ⊗ᵢ S.normalizeWordIso B) ≪≫
        (listTensorAppendIso FreeMonoidal.of (S.boundaryWord A) (S.boundaryWord B)).symm := by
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
  exact (h.trans hinv.symm).trans (Category.id_comp _).symm

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordModel_η : η S.toWordModel = 𝟙 _ := by
  simp only [← Functor.Monoidal.inv_ε, toWordModel_ε]
  exact IsIso.inv_id

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordModel_δ (A B : S.FreeMonoidal) : δ S.toWordModel A B = 𝟙 _ := by
  simp only [← Functor.Monoidal.inv_μ, toWordModel_μ]
  exact IsIso.inv_id

/-- Flattening the right-associated tensor of a boundary word recovers that word. -/
@[simp]
theorem boundaryWord_listTensor (l : S.WordModel) :
    S.boundaryWord (listTensor FreeMonoidal.of l) = l := by
  induction (l : List S.Obj) with
  | nil => rfl
  | cons a l ih =>
    simpa only [listTensor_cons, boundaryWord_tensor, boundaryWord_of,
      List.append] using congrArg (fun rest : S.WordModel ↦ List.append [a] rest) ih

/-- Normalization of a right-associated word is transport along its computed boundary. -/
theorem normalizeWordIso_listTensor (l : S.WordModel) :
    S.normalizeWordIso (listTensor FreeMonoidal.of l) =
      eqToIso (congrArg (listTensor FreeMonoidal.of) (S.boundaryWord_listTensor l).symm) := by
  induction (l : List S.Obj) with
  | nil => exact S.normalizeWordIso_tensorUnit
  | cons a l ih =>
    -- The tensor normalization lemma computes the right-associated product of a cons.
    change S.normalizeWordIso (FreeMonoidal.of a ⊗ listTensor FreeMonoidal.of l) = _
    rw [normalizeWordIso_tensor, normalizeWordIso_of, ih]
    have normalizeCons (m : S.WordModel) (h : l = m) :
        ((ρ_ (FreeMonoidal.of a : S.FreeMonoidal)).symm ⊗ᵢ
          eqToIso (congrArg (listTensor FreeMonoidal.of) h)) ≪≫
          (listTensorAppendIso FreeMonoidal.of [a] m).symm =
        eqToIso (congrArg (fun tail : S.WordModel ↦
          listTensor FreeMonoidal.of (a :: tail)) h) := by
      subst m
      ext
      simp only [Iso.trans_hom, tensorIso_hom, eqToIso.hom, Iso.symm_hom, eqToHom_refl,
        tensorHom_id, listTensorAppendIso_cons, listTensorAppendIso_nil, Iso.trans_inv,
        whiskerLeftIso_inv, Iso.symm_inv]
      monoidal
    exact normalizeCons _ (S.boundaryWord_listTensor l).symm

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

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A monoidal functor into a word category sends boundary normalization to equality transport
if its tensorator and oplax unit are equality transports. -/
theorem exists_map_normalizeWordIso_hom_eq_eqToHom {D κ : Type*} [Category* D]
    [MonoidalCategory D] {Y : κ → D} (F : S.FreeMonoidal ⥤ ListTensorCategory Y) [F.Monoidal]
    (hμ : ∀ A B, ∃ h, μ F A B = eqToHom h) (hη : ∃ h, η F = eqToHom h) (A : S.FreeMonoidal) :
    ∃ h, F.map (S.normalizeWordIso A).hom = eqToHom h := by
  have hδ (A B : S.FreeMonoidal) : ∃ h, δ F A B = eqToHom h := by
    obtain ⟨h, e⟩ := hμ A B
    exact ⟨h.symm, by simp only [← Functor.Monoidal.inv_μ, e, inv_eqToHom]⟩
  have hε : ∃ h, ε F = eqToHom h := by
    obtain ⟨h, e⟩ := hη
    exact ⟨h.symm, by simp only [← Functor.Monoidal.inv_η, e, inv_eqToHom]⟩
  obtain ⟨A⟩ := A
  induction A with
  | of a =>
    -- The boundary of a generator is a singleton, evaluated as a tensor with the unit.
    change ∃ h, F.map (S.normalizeWordIso (FreeMonoidal.of a)).hom = eqToHom h
    rw [normalizeWordIso_of, Iso.symm_hom]
    change ∃ h, F.map (Y := FreeMonoidal.of a ⊗ 𝟙_ _) (ρ_ (FreeMonoidal.of a)).inv = eqToHom h
    rw [Functor.Monoidal.map_rightUnitor_inv F]
    obtain ⟨_, hε⟩ := hε
    obtain ⟨_, hμ⟩ := hμ (FreeMonoidal.of a) (𝟙_ S.FreeMonoidal)
    conv =>
      enter [1, h, 1]
      simp only [hε, hμ, whiskerLeft_eqToHom, ListTensorCategory.rightUnitor_eq_eqToIso,
        eqToIso.inv, eqToHom_trans]
    exact ⟨_, rfl⟩
  | unit =>
    -- The empty boundary evaluates to the unit.
    change ∃ h, F.map (S.normalizeWordIso (𝟙_ _)).hom = eqToHom h
    rw [normalizeWordIso_tensorUnit, Iso.refl_hom]
    exact ⟨rfl, (F.map_id _).trans (eqToHom_refl _ _).symm⟩
  | tensor X Y ihX ihY =>
    -- Compute normalization on the tensor of the two wrapped formal expressions.
    change ∃ h, F.map (S.normalizeWordIso ((⟨X⟩ : S.FreeMonoidal) ⊗ ⟨Y⟩)).hom = eqToHom h
    obtain ⟨_, hx⟩ := ihX
    obtain ⟨_, hy⟩ := ihY
    obtain ⟨_, happ⟩ := F.exists_map_listTensorAppendIso_inv_eq_eqToHom (X := FreeMonoidal.of)
      hμ hη (S.boundaryWord ⟨X⟩) (S.boundaryWord ⟨Y⟩)
    obtain ⟨_, hμ⟩ := hμ ((ListTensorCategory.eval FreeMonoidal.of).obj (S.boundaryWord ⟨X⟩))
      ((ListTensorCategory.eval FreeMonoidal.of).obj (S.boundaryWord ⟨Y⟩))
    obtain ⟨_, hδ⟩ := hδ ⟨X⟩ ⟨Y⟩
    rw [normalizeWordIso_tensor, Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
    -- Use the concatenated word as the endpoint of the composite.
    change ∃ h, F.map (Y := listTensor FreeMonoidal.of
        (List.append (S.boundaryWord ⟨X⟩) (S.boundaryWord ⟨Y⟩)))
      (((S.normalizeWordIso ⟨X⟩).hom ⊗ₘ (S.normalizeWordIso ⟨Y⟩).hom) ≫
        (listTensorAppendIso FreeMonoidal.of (S.boundaryWord ⟨X⟩) (S.boundaryWord ⟨Y⟩)).inv) =
      eqToHom h
    rw [F.map_comp, Functor.Monoidal.map_tensor F]
    conv =>
      enter [1, h, 1]
      simp only [hμ, hδ, hx, hy, happ, eqToHom_tensorHom_eqToHom, eqToHom_trans]
    exact ⟨_, rfl⟩

variable {S} {T : TensorSignature.{u', v'}}

namespace Substitution

/-- Substitution flattens each substituted object in place, in the original port order.
Use a pre-simp rule so that it fires before `toFunctor_obj`. -/
@[simp↓]
theorem boundaryWord_toFunctor_obj (σ : Substitution S T) (A : S.FreeMonoidal) :
    T.boundaryWord (σ.toFunctor.obj A) =
      List.flatMap (fun a ↦ T.boundaryWord (σ.obj a)) (S.boundaryWord A) := by
  simp only [boundaryWord, toFunctor_obj, FreeMonoidal.as_projectObj]
  exact FreeMonoidalCategory.word_projectObj _ A.as

/-- Apply a coupon substitution between the strict word models. -/
@[expose]
noncomputable def toWordFunctor (σ : Substitution S T) : S.WordModel ⥤ T.WordModel :=
  (S.wordModelEquiv.functor ⋙ σ.toFunctor) ⋙ T.wordModelEquiv.inverse

noncomputable instance (σ : Substitution S T) : Functor.Monoidal (C := no_index S.WordModel)
    (D := no_index T.WordModel) σ.toWordFunctor :=
  inferInstanceAs ((S.wordModelEquiv.functor ⋙ σ.toFunctor) ⋙ T.wordModelEquiv.inverse).Monoidal

@[simp]
theorem toWordFunctor_obj (σ : Substitution S T) (l : S.WordModel) :
    σ.toWordFunctor.obj l = List.flatMap (fun a ↦ T.boundaryWord (σ.obj a)) l := by
  unfold toWordFunctor
  simp only [Functor.comp_obj, wordModelEquiv_inverse, wordModelEquiv_functor, toWordModel_obj,
    boundaryWord_toFunctor_obj, inducedFunctor_obj, boundaryWord_listTensor]

@[simp]
theorem toWordFunctor_map (σ : Substitution S T) {l m : S.WordModel} (f : l ⟶ m) :
    σ.toWordFunctor.map f = T.toWordModel.map (σ.toFunctor.map f.hom) := (rfl)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
private theorem toFunctorCompToWordModel_μ (σ : Substitution S T) (A B : S.FreeMonoidal) :
    μ (σ.toFunctor ⋙ T.toWordModel) A B = 𝟙 _ := by
  rw [comp_μ, σ.toFunctor_μ, T.toWordModel_μ]
  exact (congrArg (𝟙 _ ≫ ·) (T.toWordModel.map_id _)).trans (Category.id_comp _)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
private theorem toFunctorCompToWordModel_η (σ : Substitution S T) :
    η (σ.toFunctor ⋙ T.toWordModel) = 𝟙 _ := by
  rw [comp_η, σ.toFunctor_η, T.toWordModel_η]
  exact (congrArg (· ≫ 𝟙 _) (T.toWordModel.map_id _)).trans (Category.id_comp _)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- Substitution followed by word normalization sends the boundary comparison to transport
along the equality of the substituted words. -/
theorem map_normalizeWordIso_hom (σ : Substitution S T) (A : S.FreeMonoidal) :
    T.toWordModel.map (σ.toFunctor.map (S.normalizeWordIso A).hom) =
      eqToHom ((σ.boundaryWord_toFunctor_obj A).trans
        (σ.toWordFunctor_obj (S.boundaryWord A)).symm) := by
  obtain ⟨_, h⟩ := S.exists_map_normalizeWordIso_hom_eq_eqToHom (σ.toFunctor ⋙ T.toWordModel)
    (fun X Y ↦ ⟨rfl, σ.toFunctorCompToWordModel_μ X Y⟩) ⟨rfl, σ.toFunctorCompToWordModel_η⟩ A
  exact h

/-- Substituting a normalized morphism applies the parenthesized substitution and transports
its normalized image to the substituted source and target words. -/
theorem toWordFunctor_map_toWordModel_map (σ : Substitution S T) {A B : S.FreeMonoidal}
    (f : A ⟶ B) :
    σ.toWordFunctor.map (S.toWordModel.map f) =
      eqToHom ((σ.toWordFunctor_obj (S.boundaryWord A)).trans
        (σ.boundaryWord_toFunctor_obj A).symm) ≫
      T.toWordModel.map (σ.toFunctor.map f) ≫
      eqToHom ((σ.boundaryWord_toFunctor_obj B).trans
        (σ.toWordFunctor_obj (S.boundaryWord B)).symm) := by
  have hinv :
      T.toWordModel.map (σ.toFunctor.map (S.normalizeWordIso A).inv) =
        eqToHom ((σ.toWordFunctor_obj (S.boundaryWord A)).trans
          (σ.boundaryWord_toFunctor_obj A).symm) := by
    have h := Iso.hom_inv_id_map (S.normalizeWordIso A) (σ.toFunctor ⋙ T.toWordModel)
    -- Expose the two maps of the composite to apply the normalization transport law.
    change T.toWordModel.map (σ.toFunctor.map (S.normalizeWordIso A).hom) ≫
      T.toWordModel.map (σ.toFunctor.map (S.normalizeWordIso A).inv) = 𝟙 _ at h
    exact ((eqToHom_comp_iff _ _ _).mp (by rwa [σ.map_normalizeWordIso_hom] at h)).trans
      (Category.comp_id _)
  rw [toWordFunctor_map, toWordModel_map_hom]
  exact ((σ.toFunctor ⋙ T.toWordModel).map_comp _ _).trans
    (congrArg₂ (· ≫ ·) hinv (((σ.toFunctor ⋙ T.toWordModel).map_comp _ _).trans
      (congrArg (_ ≫ ·) (σ.map_normalizeWordIso_hom B))))

/-- Substituting a generating coupon gives the normalized replacement with the substituted
word boundaries. The pre-simp rule computes it before the general unfolding of the map. -/
@[simp↓]
theorem toWordFunctor_map_wordCoupon (σ : Substitution S T) (g : S.Coupon) :
    σ.toWordFunctor.map (S.wordCoupon g) =
      eqToHom ((σ.toWordFunctor_obj (S.boundaryWord ⟨S.src g⟩)).trans
        (σ.boundaryWord_toFunctor_obj ⟨S.src g⟩).symm) ≫
      T.toWordModel.map (FreeMonoidal.homMk (σ.coupon g)) ≫
      eqToHom ((σ.boundaryWord_toFunctor_obj ⟨S.tgt g⟩).trans
        (σ.toWordFunctor_obj (S.boundaryWord ⟨S.tgt g⟩)).symm) := by
  exact (σ.toWordFunctor_map_toWordModel_map (FreeMonoidal.coupon g)).trans
    (congrArg (fun f ↦ _ ≫ T.toWordModel.map f ≫ _) (σ.toFunctor_map_coupon g))

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordFunctor_ε (σ : Substitution S T) : ε σ.toWordFunctor = 𝟙 _ := by
  -- Use the evaluation and normalization functors to expose the composite constraints.
  change ε ((ListTensorCategory.eval FreeMonoidal.of ⋙ σ.toFunctor) ⋙ T.toWordModel) = _
  rw [comp_ε, comp_ε, ListTensorCategory.eval_ε, σ.toFunctor_ε, T.toWordModel_ε]
  -- Identify the units at the intermediate objects of the composite.
  change 𝟙 (𝟙_ T.WordModel) ≫ T.toWordModel.map
    (𝟙 (𝟙_ T.FreeMonoidal) ≫ σ.toFunctor.map (𝟙 (𝟙_ S.FreeMonoidal))) = _
  have h : 𝟙 (𝟙_ T.FreeMonoidal) ≫ 𝟙 (σ.toFunctor.obj (𝟙_ S.FreeMonoidal)) =
      𝟙 (𝟙_ T.FreeMonoidal) := Category.id_comp _
  rw [σ.toFunctor.map_id]
  exact (congrArg (fun f ↦ 𝟙 _ ≫ T.toWordModel.map f) h).trans
    ((Category.id_comp _).trans (T.toWordModel.map_id _))

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordFunctor_η (σ : Substitution S T) : η σ.toWordFunctor = 𝟙 _ := by
  simp only [← Functor.Monoidal.inv_ε, toWordFunctor_ε]
  exact IsIso.inv_id

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordFunctor_μ (σ : Substitution S T) (l m : S.WordModel) :
    μ σ.toWordFunctor l m = eqToHom (by
      simp only [ListTensorCategory.tensorObj_eq_append, toWordFunctor_obj]
      exact List.flatMap_append.symm) := by
  let F := σ.toFunctor ⋙ T.toWordModel
  let : F.Monoidal := inferInstanceAs (σ.toFunctor ⋙ T.toWordModel).Monoidal
  obtain ⟨_, h⟩ := F.exists_map_listTensorAppendIso_inv_eq_eqToHom
    (fun A B ↦ ⟨rfl, σ.toFunctorCompToWordModel_μ A B⟩) ⟨rfl, σ.toFunctorCompToWordModel_η⟩ l m
  -- Expand the tensorator at the original association used in toWordFunctor.
  change μ ((ListTensorCategory.eval FreeMonoidal.of ⋙ σ.toFunctor) ⋙ T.toWordModel) l m = _
  rw [comp_μ, comp_μ, ListTensorCategory.eval_μ, σ.toFunctor_μ, T.toWordModel_μ]
  -- Identify the tensor endpoints of the identity constraints.
  change 𝟙 _ ≫ T.toWordModel.map (𝟙 _ ≫
    σ.toFunctor.map (listTensorAppendIso FreeMonoidal.of l m).inv) = _
  have h' := congrArg (fun f ↦ 𝟙 _ ≫ f) h
  exact (congrArg (fun f ↦ 𝟙 _ ≫ T.toWordModel.map f) (Category.id_comp _)).trans
    (h'.trans (Category.id_comp _))

open Functor.LaxMonoidal Functor.OplaxMonoidal in
@[simp]
theorem toWordFunctor_δ (σ : Substitution S T) (l m : S.WordModel) :
    δ σ.toWordFunctor l m = eqToHom (by
      simp only [ListTensorCategory.tensorObj_eq_append, toWordFunctor_obj]
      exact List.flatMap_append) := by
  simp only [← Functor.Monoidal.inv_μ, toWordFunctor_μ, inv_eqToHom]

/-- Identity substitution acts as the identity on words and their morphisms. -/
@[simp]
theorem toWordFunctor_id : (Substitution.id S).toWordFunctor = 𝟭 S.WordModel := by
  rw [toWordFunctor, toFunctor_id, Functor.comp_id, wordModelEquiv_functor,
    wordModelEquiv_inverse, eval_comp_toWordModel]

/-- Evaluating substituted words in the parenthesized free category agrees with
performing substitution there. -/
noncomputable def toWordFunctorCompEvalIso (σ : Substitution S T) :
    σ.toWordFunctor ⋙ T.wordModelEquiv.functor ≅ S.wordModelEquiv.functor ⋙ σ.toFunctor :=
  Iso.compInverseIso (H := T.wordModelEquiv.symm)
    (F := (S.wordModelEquiv.functor ⋙ σ.toFunctor) ⋙ T.wordModelEquiv.symm.functor)
    (Iso.refl _)

instance (σ : Substitution S T) : NatTrans.IsMonoidal (C := no_index S.WordModel)
    σ.toWordFunctorCompEvalIso.hom := by
  let G := S.wordModelEquiv.functor ⋙ σ.toFunctor
  let : G.Monoidal := inferInstanceAs (S.wordModelEquiv.functor ⋙ σ.toFunctor).Monoidal
  let : (G ⋙ T.wordModelEquiv.symm.functor).Monoidal :=
    inferInstanceAs (G ⋙ T.wordModelEquiv.inverse).Monoidal
  let : NatTrans.IsMonoidal (Iso.refl (G ⋙ T.wordModelEquiv.symm.functor)).hom :=
    NatTrans.IsMonoidal.id
  exact NatTrans.IsMonoidal.isMonoidal_compInverseIso_hom (H := T.wordModelEquiv.symm)
    (G := G) (Iso.refl (G ⋙ T.wordModelEquiv.symm.functor))

@[simp]
theorem toWordFunctorCompEvalIso_hom_app (σ : Substitution S T) (l : S.WordModel) :
    σ.toWordFunctorCompEvalIso.hom.app l =
      (T.normalizeWordIso (σ.toFunctor.obj (listTensor FreeMonoidal.of l))).inv := by
  unfold toWordFunctorCompEvalIso
  rw [Iso.compInverseIso_hom_app]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.map_id, Equivalence.symm_unitIso,
    Iso.symm_inv, wordModelEquiv_counitIso_hom_app]
  exact Category.id_comp _

@[simp]
theorem toWordFunctorCompEvalIso_inv_app (σ : Substitution S T) (l : S.WordModel) :
    σ.toWordFunctorCompEvalIso.inv.app l =
      (T.normalizeWordIso (σ.toFunctor.obj (listTensor FreeMonoidal.of l))).hom := by
  unfold toWordFunctorCompEvalIso
  rw [Iso.compInverseIso_inv_app]
  simp only [Iso.refl_inv, NatTrans.id_app, Equivalence.symm_unitIso,
    Iso.symm_hom, wordModelEquiv_counitIso_inv_app]
  exact Category.comp_id _

variable {U : TensorSignature}

/-- The word functor of a composite substitution agrees with successive word substitutions. -/
noncomputable def toWordFunctorCompIso (σ : Substitution S T) (τ : Substitution T U) :
    (σ.comp τ).toWordFunctor ≅ σ.toWordFunctor ⋙ τ.toWordFunctor :=
  Functor.isoWhiskerRight
    ((Functor.isoWhiskerLeft S.wordModelEquiv.functor (eqToIso (toFunctor_comp σ τ)) ≪≫
      (Functor.associator S.wordModelEquiv.functor σ.toFunctor τ.toFunctor).symm) ≪≫
      (Functor.isoWhiskerRight σ.toWordFunctorCompEvalIso.symm τ.toFunctor ≪≫
        Functor.associator σ.toWordFunctor T.wordModelEquiv.functor τ.toFunctor))
    U.wordModelEquiv.inverse ≪≫
      Functor.associator σ.toWordFunctor (T.wordModelEquiv.functor ⋙ τ.toFunctor)
        U.wordModelEquiv.inverse

instance (σ : Substitution S T) (τ : Substitution T U) :
    NatTrans.IsMonoidal (C := no_index S.WordModel) (σ.toWordFunctorCompIso τ).hom := by
  have : NatTrans.IsMonoidal σ.toWordFunctorCompEvalIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal σ.toWordFunctorCompEvalIso.inv)
  let first := Functor.whiskerRight
      ((Functor.whiskerLeft S.wordModelEquiv.functor (eqToIso (toFunctor_comp σ τ)).hom ≫
        (Functor.associator S.wordModelEquiv.functor σ.toFunctor τ.toFunctor).inv) ≫
        (Functor.whiskerRight σ.toWordFunctorCompEvalIso.symm.hom τ.toFunctor ≫
          (Functor.associator σ.toWordFunctor T.wordModelEquiv.functor τ.toFunctor).hom))
      U.wordModelEquiv.inverse
  let second := (Functor.associator σ.toWordFunctor (T.wordModelEquiv.functor ⋙ τ.toFunctor)
    U.wordModelEquiv.inverse).hom
  have : NatTrans.IsMonoidal first := by
    dsimp only [first]
    infer_instance
  have : NatTrans.IsMonoidal second := by
    dsimp only [second]
    infer_instance
  -- Compute the two components of the comparison before synthesizing monoidality.
  exact NatTrans.IsMonoidal.comp (τ := first) second

@[simp]
theorem toWordFunctorCompIso_hom_app (σ : Substitution S T) (τ : Substitution T U)
    (l : S.WordModel) :
    (σ.toWordFunctorCompIso τ).hom.app l =
      U.wordModelEquiv.inverse.map
        (eqToHom (Functor.congr_obj (toFunctor_comp σ τ) (S.wordModelEquiv.functor.obj l)) ≫
          τ.toFunctor.map (σ.toWordFunctorCompEvalIso.inv.app l)) := by
  unfold toWordFunctorCompIso toWordFunctor
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, eqToIso.hom, eqToHom_app, NatTrans.comp_app,
    Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app, Functor.map_comp,
    Category.comp_id]
  exact congrArg (fun f ↦ _ ≫ U.wordModelEquiv.inverse.map (τ.toFunctor.map f))
    (congrArg (fun α ↦ α.app l) (Iso.symm_hom σ.toWordFunctorCompEvalIso))

@[simp]
theorem toWordFunctorCompIso_inv_app (σ : Substitution S T) (τ : Substitution T U)
    (l : S.WordModel) :
    (σ.toWordFunctorCompIso τ).inv.app l =
      U.wordModelEquiv.inverse.map
        (τ.toFunctor.map (σ.toWordFunctorCompEvalIso.hom.app l) ≫
          eqToHom (Functor.congr_obj (toFunctor_comp σ τ)
            (S.wordModelEquiv.functor.obj l)).symm) := by
  unfold toWordFunctorCompIso toWordFunctor
  simp only [Iso.trans_inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, eqToIso.inv, eqToHom_app, NatTrans.comp_app,
    Iso.symm_inv, Functor.associator_hom_app, Functor.associator_inv_app, Functor.map_comp,
    Category.id_comp]
  exact congrArg (fun f ↦ U.wordModelEquiv.inverse.map (τ.toFunctor.map f) ≫ _)
    (congrArg (fun α ↦ α.app l) (Iso.symm_inv σ.toWordFunctorCompEvalIso))

end Substitution

end TauCeti.TensorSignature
