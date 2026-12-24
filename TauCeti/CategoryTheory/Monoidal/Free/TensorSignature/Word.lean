/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.TensorSignature.Substitution
public import TauCeti.CategoryTheory.Monoidal.ListTensor.Category

/-!
# The strict word model of a tensor signature

Flattening the boundaries of a morphism in the free monoidal category gives a morphism between
words of ports, with the same coupon content. Concatenation is the tensor on boundaries.
The comparison is a strong monoidal equivalence built using the ordered tensor products
`listTensor` and the arbitrary-coupon free category `TensorSignature.FreeMonoidal`.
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
  FreeMonoidalCategory.projectObj (fun a ↦ ([a] : S.WordModel)) A.as

@[simp]
theorem boundaryWord_of (a : S.Obj) : S.boundaryWord (FreeMonoidal.of a) = [a] := (rfl)

@[simp]
theorem boundaryWord_tensorUnit : S.boundaryWord (𝟙_ S.FreeMonoidal) = [] := (rfl)

@[simp]
theorem boundaryWord_tensor (A B : S.FreeMonoidal) :
    S.boundaryWord (A ⊗ B) = List.append (S.boundaryWord A) (S.boundaryWord B) := (rfl)

/-- Sending a parenthesized boundary to its right-associated tensor word uses only
the canonical structural maps. -/
noncomputable def normalizeWordIso (A : S.FreeMonoidal) :
    A ≅ (ListTensorCategory.eval FreeMonoidal.of).obj (S.boundaryWord A) := by
  obtain ⟨A⟩ := A
  induction A with
  | of a => exact (ρ_ (FreeMonoidal.of a)).symm
  | unit => exact Iso.refl _
  | tensor A B ihA ihB =>
    exact (ihA ⊗ᵢ ihB) ≪≫
      (listTensorAppendIso FreeMonoidal.of (S.boundaryWord ⟨A⟩) (S.boundaryWord ⟨B⟩)).symm

@[simp]
theorem normalizeWordIso_of (a : S.Obj) :
    S.normalizeWordIso (FreeMonoidal.of a) = (ρ_ (FreeMonoidal.of a)).symm := (rfl)

@[simp]
theorem normalizeWordIso_tensorUnit :
    S.normalizeWordIso (𝟙_ S.FreeMonoidal) = Iso.refl _ := (rfl)

/-- The tensor boundary comparison first normalizes the factors and then concatenates them. -/
theorem normalizeWordIso_tensor (A B : S.FreeMonoidal) :
    S.normalizeWordIso (A ⊗ B) =
      (S.normalizeWordIso A ⊗ᵢ S.normalizeWordIso B) ≪≫
        (listTensorAppendIso FreeMonoidal.of (S.boundaryWord A) (S.boundaryWord B)).symm := by
  cases A
  cases B
  rfl

/-- The normalization functor acts on a morphism by changing its two parenthesized boundaries
using `normalizeWordIso`. -/
@[expose]
noncomputable def toWordModel : S.FreeMonoidal ⥤ S.WordModel where
  obj := S.boundaryWord
  map f := InducedCategory.homMk
    ((S.normalizeWordIso _).inv ≫ f ≫ (S.normalizeWordIso _).hom)
  map_id A := by ext; simp
  map_comp f g := by ext; simp

@[simp]
theorem toWordModel_obj (A : S.FreeMonoidal) : S.toWordModel.obj A = S.boundaryWord A := (rfl)

@[simp]
theorem toWordModel_map_hom {A B : S.FreeMonoidal} (f : A ⟶ B) :
    (S.toWordModel.map f).hom = (S.normalizeWordIso A).inv ≫ f ≫ (S.normalizeWordIso B).hom :=
  (rfl)

/-- A generating coupon with its ordered source and target words. Both boundaries may be
empty, in which case the coupon gives a scalar of the word model. -/
noncomputable def wordCoupon (g : S.Coupon) :
    S.boundaryWord ⟨S.src g⟩ ⟶ S.boundaryWord ⟨S.tgt g⟩ :=
  S.toWordModel.map (FreeMonoidal.coupon g)

@[simp]
theorem wordCoupon_hom (g : S.Coupon) :
    (S.wordCoupon g).hom =
      (S.normalizeWordIso ⟨S.src g⟩).inv ≫ FreeMonoidal.coupon g ≫
        (S.normalizeWordIso ⟨S.tgt g⟩).hom := (rfl)

/-- The explicit equivalence evaluates words in one direction and normalizes parentheses
in the other direction. -/
@[expose]
noncomputable def wordModelEquiv : S.WordModel ≌ S.FreeMonoidal :=
  CategoryTheory.Equivalence.mk (ListTensorCategory.eval FreeMonoidal.of) S.toWordModel
    (NatIso.ofComponents (fun l ↦ InducedCategory.isoMk
      (S.normalizeWordIso ((ListTensorCategory.eval FreeMonoidal.of).obj l))) (by
      intro l m f
      ext
      simp only [Functor.comp_obj, inducedFunctor_obj, Functor.id_obj, Functor.id_map,
        InducedCategory.comp_hom, InducedCategory.isoMk, InducedCategory.homMk_hom,
        Functor.comp_map, toWordModel_map_hom, inducedFunctor_map]
      -- Identify the common intermediate tensor in the induced category.
      erw [Iso.hom_inv_id_assoc]
      rfl))
    (NatIso.ofComponents (fun A ↦ (S.normalizeWordIso A).symm) (by
      intro A B f
      simp only [Functor.comp_obj, inducedFunctor_obj, Functor.id_obj, Functor.comp_map,
        inducedFunctor_map, toWordModel_map_hom, Iso.symm_hom, Functor.id_map]
      -- Composition may infer the intermediate tensor through eval or through the induced hom.
      erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]))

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
    S.wordModelEquiv.inverse := S.wordModelEquiv.inverseMonoidal

instance : S.wordModelEquiv.IsMonoidal := by
  infer_instance

/-- The comparison with the parenthesized category removes the normalization. In an
arbitrary monoidal target, applying a strong monoidal functor to this map gives the comparison
of evaluations by `CategoryTheory.Equivalence.invFunIdAssoc`. -/
@[simp]
theorem wordModelEquiv_counitIso_hom_app (A : S.FreeMonoidal) :
    S.wordModelEquiv.counitIso.hom.app A = (S.normalizeWordIso A).inv := (rfl)

/-- Flattening the right-associated tensor of a boundary word recovers that word. -/
@[simp]
theorem boundaryWord_listTensor (l : S.WordModel) :
    S.boundaryWord (listTensor FreeMonoidal.of l) = l := by
  induction (l : List S.Obj) with
  | nil => rfl
  | cons a l ih =>
    simpa only [listTensor_cons, boundaryWord_tensor, boundaryWord_of,
      List.append] using congrArg (fun rest : S.WordModel ↦ List.append [a] rest) ih

variable {S} {T : TensorSignature.{u', v'}}

namespace Substitution

/-- Substitution flattens each substituted object in place, in the original port order. -/
theorem boundaryWord_toFunctor_obj (σ : Substitution S T) (A : S.FreeMonoidal) :
    T.boundaryWord (σ.toFunctor.obj A) =
      List.flatMap (fun a ↦ T.boundaryWord (σ.obj a)) (S.boundaryWord A) := by
  obtain ⟨A⟩ := A
  induction A with
  | of a =>
    -- The object interpreter sends an atom to its specified substitution object.
    change T.boundaryWord (σ.obj a) = List.flatMap _ ([a] : List S.Obj)
    simp
  | unit => rfl
  | tensor A B ihA ihB =>
    -- The substitution interpreter is strict on parenthesized objects.
    change T.boundaryWord (σ.toFunctor.obj (⟨A⟩ : S.FreeMonoidal) ⊗ σ.toFunctor.obj ⟨B⟩) =
      List.flatMap _ (S.boundaryWord ((⟨A⟩ : S.FreeMonoidal) ⊗ ⟨B⟩))
    simp only [boundaryWord_tensor, ihA, ihB]
    exact List.flatMap_append.symm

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

/-- Evaluating substituted words in the parenthesized free category agrees with
performing substitution there. -/
noncomputable def toWordFunctorCompEvalIso (σ : Substitution S T) :
    σ.toWordFunctor ⋙ T.wordModelEquiv.functor ≅ S.wordModelEquiv.functor ⋙ σ.toFunctor :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ T.wordModelEquiv.counitIso ≪≫
    (S.wordModelEquiv.functor ⋙ σ.toFunctor).rightUnitor

instance (σ : Substitution S T) : NatTrans.IsMonoidal (C := no_index S.WordModel)
    σ.toWordFunctorCompEvalIso.hom := by
  have : T.wordModelEquiv.counitIso.hom.IsMonoidal :=
    inferInstanceAs T.wordModelEquiv.counit.IsMonoidal
  let F := S.wordModelEquiv.functor ⋙ σ.toFunctor
  let : F.Monoidal := inferInstanceAs (S.wordModelEquiv.functor ⋙ σ.toFunctor).Monoidal
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((F.associator T.wordModelEquiv.inverse T.wordModelEquiv.functor).hom ≫
      Functor.whiskerLeft F T.wordModelEquiv.counitIso.hom ≫ F.rightUnitor.hom))

@[simp]
theorem toWordFunctorCompEvalIso_hom_app (σ : Substitution S T) (l : S.WordModel) :
    σ.toWordFunctorCompEvalIso.hom.app l =
      (T.normalizeWordIso (σ.toFunctor.obj (listTensor FreeMonoidal.of l))).inv := by
  -- The associator and right unitor of functor composition have identity components.
  change 𝟙 _ ≫ T.wordModelEquiv.counitIso.hom.app ((S.wordModelEquiv.functor ⋙ σ.toFunctor).obj l)
    ≫ 𝟙 _ = _
  simp only [Category.id_comp, wordModelEquiv_counitIso_hom_app,
    Functor.comp_obj, Functor.id_obj, inducedFunctor_obj]
  exact Category.comp_id _

end Substitution

end TauCeti.TensorSignature
