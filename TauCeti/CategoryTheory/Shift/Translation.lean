/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Shift.Basic
import TauCeti.CategoryTheory.EqToHom
import TauCeti.CategoryTheory.Thin

/-!
# Translation of functors on a preordered additive monoid

Let `Γ` be a preordered additive commutative monoid, regarded as a category through its order. A
functor `F : Γ ⥤ C` is a `Γ`-indexed filtered system in `C`, and it can be translated: `F⟦v⟧` is
the system `d ↦ F (d + v)`. The translations form an additive action of `Γ` on `Γ ⥤ C`, that is, a
shift in the sense of `CategoryTheory.HasShift`; for `Γ = ℤ` this is the reindexing of a
filtration. The shift is not a global instance, because functor categories may carry other shifts.

For decreasing systems `F : Γᵒᵖ ⥤ C`, reindexing along the opposite of the translation by `v` and
evaluating at `d` is evaluating at `d + v`, compatibly with the transition maps.

If a property `P` of functors `Γ ⥤ C` is preserved by the translations, they also act on the full
subcategory of the functors with this property. There too the members and the maps of `F⟦v⟧`, and
the comparisons `F⟦0⟧ ≅ F` and `F⟦v⟧⟦w⟧ ≅ F⟦v + w⟧`, are given by those of `F`.

## Main declarations

* `TauCeti.Shift.translation`: translation by `v`, as a functor `Γ ⥤ Γ`.
* `TauCeti.Shift.translationShift`: the shift of `Γ ⥤ C` by `Γ` given by translation.
* `TauCeti.Shift.translationShift_shiftFunctor_obj_obj`,
  `TauCeti.Shift.translationShift_shiftFunctor_obj_map` and
  `TauCeti.Shift.translationShift_shiftFunctor_map_app`: the values of the shift functors.
* `TauCeti.Shift.translationCompEvaluationIso`: reindexing a system `Γᵒᵖ ⥤ C` along the translation
  by `v` and evaluating at `d` is evaluating at `d + v`.
* `TauCeti.Shift.whiskerLeft_evaluation_map_comp_translationCompEvaluationIso_hom`: the transition
  maps of a reindexed system are those of the system.
* `TauCeti.Shift.fullSubcategoryTranslationShift`: the shift of a full subcategory of `Γ ⥤ C` by
  translation, with lemmas on the shift functors and on the comparisons `shiftFunctorZero`,
  `shiftFunctorZero'`, `shiftFunctorAdd`, `shiftFunctorAdd'` and `shiftFunctorCompIsoId`.
-/

public section

namespace TauCeti.Shift

open _root_.CategoryTheory Functor Opposite

universe w v u

variable {Γ : Type w} [AddCommMonoid Γ] [Preorder Γ] [AddRightMono Γ]

/-- Translation by `v` on a preordered additive commutative monoid, as a functor. -/
@[expose, simps! obj]
def translation (v : Γ) : Γ ⥤ Γ :=
  Monotone.functor (f := fun d ↦ d + v) fun _ _ h ↦ add_le_add_left h v

variable {C : Type u} [Category.{v} C]

omit [Preorder Γ] [AddRightMono Γ] in
private theorem add_add_eq (d v w : Γ) : d + (v + w) = d + w + v := by
  rw [add_comm v w, add_assoc]

variable (Γ C)

/-- The shift of the category of functors `Γ ⥤ C` by translation: `F⟦v⟧` is `d ↦ F (d + v)`. -/
-- The body is exposed because the lemmas below on the maps, and on `shiftFunctorZero` and
-- `shiftFunctorAdd`, compare morphisms between members of `F⟦v⟧` with morphisms between members of
-- `F`. Without it these statements are not type-correct, or need `eqToHom` transports.
@[expose, instance_reducible]
def translationShift : HasShift (Γ ⥤ C) Γ :=
  hasShiftMk _ _
    { F v := (whiskeringLeft Γ Γ C).obj (translation v)
      zero := NatIso.ofComponents
        (fun F ↦ NatIso.ofComponents (fun d ↦ eqToIso (congrArg F.obj (add_zero d)))
          fun f ↦ by exact map_comp_eqToHom_of_isThin F _ _ (add_zero _) (add_zero _))
        fun f ↦ by
          ext d
          exact eqToHom_naturality f.app (add_zero d)
      add v w := NatIso.ofComponents
        (fun F ↦ NatIso.ofComponents (fun d ↦ eqToIso (congrArg F.obj (by exact add_add_eq d v w)))
          fun f ↦ by
            exact map_comp_eqToHom_of_isThin F _ _ (add_add_eq _ v w) (add_add_eq _ v w))
        fun f ↦ by
          ext d
          exact eqToHom_naturality f.app (add_add_eq d v w)
      assoc_hom_app _ _ _ F := by
        ext d
        simp [eqToHom_app]
      zero_add_hom_app _ F := by
        ext d
        simp [eqToHom_app]
      add_zero_hom_app _ F := by
        ext d
        simp [eqToHom_app] }

variable {Γ C}

/-- For the translation shift, the members of `F⟦v⟧` are `F⟦v⟧(d) = F(d + v)`. -/
@[simp]
theorem translationShift_shiftFunctor_obj_obj (F : Γ ⥤ C) (v d : Γ) :
    letI := translationShift Γ C
    (F⟦v⟧).obj d = F.obj (d + v) :=
  (rfl)

/-- For the translation shift, the maps of `F⟦v⟧` are maps of `F`. -/
theorem translationShift_shiftFunctor_obj_map (F : Γ ⥤ C) (v : Γ) {d d' : Γ} (f : d ⟶ d')
    (g : d + v ⟶ d' + v) :
    letI := translationShift Γ C
    (F⟦v⟧).map f = F.map g :=
  (rfl)

/-- For the translation shift, the component of `φ⟦v⟧` at `d` is the component of `φ` at
`d + v`. -/
@[simp]
theorem translationShift_shiftFunctor_map_app {F G : Γ ⥤ C} (φ : F ⟶ G) (v d : Γ) :
    letI := translationShift Γ C
    (φ⟦v⟧').app d = φ.app (d + v) :=
  (rfl)

/-- For the translation shift, the comparison `F⟦0⟧ ≅ F` is given by the maps of `F`. -/
theorem translationShift_shiftFunctorZero_hom_app_app (F : Γ ⥤ C) {d : Γ} (f : d + 0 ⟶ d) :
    letI := translationShift Γ C
    ((shiftFunctorZero (Γ ⥤ C) Γ).hom.app F).app d = F.map f := by
  have h := map_comp_eqToHom_of_isThin F f (𝟙 d) (add_zero d) rfl
  rw [eqToHom_refl, Category.comp_id, F.map_id, Category.comp_id] at h
  -- The component is the `eqToHom` in the field `zero` of `translationShift`, by definition.
  exact h.symm

/-- For the translation shift, the comparison `F⟦v + w⟧ ≅ F⟦v⟧⟦w⟧` is given by the maps of `F`. -/
theorem translationShift_shiftFunctorAdd_hom_app_app (F : Γ ⥤ C) {v w d : Γ}
    (f : d + (v + w) ⟶ d + w + v) :
    letI := translationShift Γ C
    ((shiftFunctorAdd (Γ ⥤ C) v w).hom.app F).app d = F.map f := by
  have h := map_comp_eqToHom_of_isThin F f (𝟙 _) (add_add_eq d v w) rfl
  rw [eqToHom_refl, Category.comp_id, F.map_id, Category.comp_id] at h
  -- The component is the `eqToHom` in the field `add` of `translationShift`, by definition.
  exact h.symm

section Evaluation

variable (C)

/-- Reindexing a system `Γᵒᵖ ⥤ C` along the translation by `v` and then evaluating at `d` is
evaluating at `d' = d + v`. -/
def translationCompEvaluationIso (v : Γ) {d d' : Γ} (hd : d + v = d') :
    (whiskeringLeft Γᵒᵖ Γᵒᵖ C).obj (translation v).op ⋙ (evaluation Γᵒᵖ C).obj (op d) ≅
      (evaluation Γᵒᵖ C).obj (op d') :=
  whiskeringLeftCompEvaluation (translation v).op (op d) ≪≫
    (evaluation Γᵒᵖ C).mapIso (eqToIso (congrArg op hd))

variable {C}

/-- The isomorphism `translationCompEvaluationIso` at a system `F` is the identification
`F(d + v) = F(d')`. -/
@[simp]
lemma translationCompEvaluationIso_hom_app (v : Γ) {d d' : Γ} (hd : d + v = d') (F : Γᵒᵖ ⥤ C) :
    (translationCompEvaluationIso C v hd).hom.app F =
      F.map (eqToHom (congrArg op hd) : op (d + v) ⟶ op d') := by
  simp only [translationCompEvaluationIso, Iso.trans_hom, NatTrans.comp_app,
    whiskeringLeftCompEvaluation_hom_app, Functor.mapIso_hom, eqToIso.hom, evaluation_map_app]
  -- The first factor is the identity of `F` at `(translation v).op.obj (op d)`, which is
  -- `op (d + v)` only by definition, so `Category.id_comp` applies but does not rewrite.
  exact Category.id_comp _

/-- The transition maps of a system reindexed along a translation are those of the system. -/
lemma whiskerLeft_evaluation_map_comp_translationCompEvaluationIso_hom {d e d' e' : Γ}
    (h : d ≤ e) (v : Γ) (hd : d + v = d') (he : e + v = e') :
    Functor.whiskerLeft ((whiskeringLeft Γᵒᵖ Γᵒᵖ C).obj (translation v).op)
        ((evaluation Γᵒᵖ C).map (homOfLE h).op) ≫ (translationCompEvaluationIso C v hd).hom =
      (translationCompEvaluationIso C v he).hom ≫
        (evaluation Γᵒᵖ C).map (homOfLE (hd ▸ he ▸ add_le_add_left h v : d' ≤ e')).op := by
  ext F
  simp only [NatTrans.comp_app, translationCompEvaluationIso_hom_app]
  exact F.map_comp_map_eq_map_comp_map _ _ _ _

end Evaluation

section FullSubcategory

variable {P : ObjectProperty (Γ ⥤ C)}

/-- The shift by translation of the full subcategory of the functors `Γ ⥤ C` with a property `P`
which is preserved by the translations. -/
-- The body is exposed for the same reason as that of `translationShift`. Mathlib's shift
-- `ObjectProperty.hasShift` on a full subcategory stable under shifts is irreducible, so with it
-- the lemmas below could not compare morphisms between members of `F⟦v⟧` and of `F`.
@[expose, instance_reducible]
def fullSubcategoryTranslationShift (hP : ∀ ⦃F : Γ ⥤ C⦄, P F → ∀ v, P (translation v ⋙ F)) :
    HasShift P.FullSubcategory Γ :=
  letI := translationShift Γ C
  P.fullyFaithfulι.hasShift
    (fun v ↦ P.lift (P.ι ⋙ (whiskeringLeft Γ Γ C).obj (translation v)) fun F ↦ hP F.property v)
    fun _ ↦ Iso.refl _

variable (hP : ∀ ⦃F : Γ ⥤ C⦄, P F → ∀ v, P (translation v ⋙ F)) (F : P.FullSubcategory)

/-- For the translation shift of a full subcategory, `F⟦v⟧(d) = F(d + v)`. -/
theorem fullSubcategoryTranslationShift_shiftFunctor_obj_obj_obj (v d : Γ) :
    letI := fullSubcategoryTranslationShift hP
    (F⟦v⟧).obj.obj d = F.obj.obj (d + v) :=
  (rfl)

/-- For the translation shift of a full subcategory, the maps of `F⟦v⟧` are maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctor_obj_obj_map (v : Γ) {d d' : Γ} (f : d ⟶ d')
    (g : d + v ⟶ d' + v) :
    letI := fullSubcategoryTranslationShift hP
    (F⟦v⟧).obj.map f = F.obj.map g :=
  (rfl)

/-- For the translation shift of a full subcategory, the component of `φ⟦v⟧` at `d` is the component
of `φ` at `d + v`. -/
theorem fullSubcategoryTranslationShift_shiftFunctor_map_hom_app {F G : P.FullSubcategory}
    (φ : F ⟶ G) (v d : Γ) :
    letI := fullSubcategoryTranslationShift hP
    (φ⟦v⟧').hom.app d = φ.hom.app (d + v) :=
  (rfl)

/-- For the translation shift of a full subcategory, the comparison `F⟦0⟧ ≅ F` is given by the maps
of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorZero_hom_app_hom_app {d : Γ} (f : d + 0 ⟶ d) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorZero P.FullSubcategory Γ).hom.app F).hom.app d = F.obj.map f := by
  let := translationShift Γ C
  let := fullSubcategoryTranslationShift hP
  have h : ((shiftFunctorZero P.FullSubcategory Γ).hom.app F).hom =
      (shiftFunctorZero _ Γ).hom.app F.obj := by
    refine (FullyFaithful.hasShift.map_zero_hom_app P.fullyFaithfulι
      (shiftFunctor P.FullSubcategory) (fun _ ↦ Iso.refl _) F).trans ?_
    -- The shift functors lift those of `Γ ⥤ C`, so the comparison between the two is an identity.
    change 𝟙 (F.obj⟦(0 : Γ)⟧) ≫ _ = _
    exact Category.id_comp _
  exact congr(NatTrans.app $h d).trans (translationShift_shiftFunctorZero_hom_app_app F.obj f)

/-- For the translation shift of a full subcategory, the comparison `F⟦v + w⟧ ≅ F⟦v⟧⟦w⟧` is given by
the maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorAdd_hom_app_hom_app {v w d : Γ}
    (f : d + (v + w) ⟶ d + w + v) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorAdd P.FullSubcategory v w).hom.app F).hom.app d = F.obj.map f := by
  let := translationShift Γ C
  let := fullSubcategoryTranslationShift hP
  have h : ((shiftFunctorAdd P.FullSubcategory v w).hom.app F).hom =
      (shiftFunctorAdd _ v w).hom.app F.obj := by
    refine (FullyFaithful.hasShift.map_add_hom_app P.fullyFaithfulι
      (shiftFunctor P.FullSubcategory) (fun _ ↦ Iso.refl _) v w F).trans ?_
    -- The shift functors lift those of `Γ ⥤ C`, so the comparisons between them are identities.
    change 𝟙 (F.obj⟦v + w⟧) ≫ _ ≫ (𝟙 (F.obj⟦v⟧))⟦w⟧' ≫ 𝟙 (F.obj⟦v⟧⟦w⟧) = _
    simp
  exact congr(NatTrans.app $h d).trans (translationShift_shiftFunctorAdd_hom_app_app F.obj f)

/-- For the translation shift of a full subcategory, the comparison `F ≅ F⟦0⟧` is given by the maps
of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorZero_inv_app_hom_app {d : Γ} (f : d ⟶ d + 0) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorZero P.FullSubcategory Γ).inv.app F).hom.app d = F.obj.map f := by
  let := fullSubcategoryTranslationShift hP
  let e := (P.ι ⋙ (evaluation _ _).obj d).mapIso ((shiftFunctorZero P.FullSubcategory Γ).app F)
  -- The source of `e` is `F⟦0⟧(d)`, which is `F(d + 0)` by definition.
  exact F.obj.inv_eq_map_of_hom_eq_map (X := d + 0) (Y := d) e
    (fullSubcategoryTranslationShift_shiftFunctorZero_hom_app_hom_app hP F (eqToHom (add_zero d))) f

/-- For the translation shift of a full subcategory, the comparison `F⟦v⟧⟦w⟧ ≅ F⟦v + w⟧` is given by
the maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorAdd_inv_app_hom_app {v w d : Γ}
    (f : d + w + v ⟶ d + (v + w)) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorAdd P.FullSubcategory v w).inv.app F).hom.app d = F.obj.map f := by
  let := fullSubcategoryTranslationShift hP
  let e := (P.ι ⋙ (evaluation _ _).obj d).mapIso ((shiftFunctorAdd P.FullSubcategory v w).app F)
  -- As above, `e` is an isomorphism `F(d + (v + w)) ≅ F(d + w + v)` by definition.
  exact F.obj.inv_eq_map_of_hom_eq_map (X := d + (v + w)) (Y := d + w + v) e
    (fullSubcategoryTranslationShift_shiftFunctorAdd_hom_app_hom_app hP F
      (eqToHom (add_add_eq d v w))) f

/-- For the translation shift of a full subcategory and `v = 0`, the comparison `F⟦v⟧ ≅ F` is given
by the maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorZero'_hom_app_hom_app {v d : Γ}
    (h : v = 0) (f : d + v ⟶ d) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorZero' P.FullSubcategory v h).hom.app F).hom.app d = F.obj.map f := by
  subst h
  rw [shiftFunctorZero'_eq_shiftFunctorZero]
  exact fullSubcategoryTranslationShift_shiftFunctorZero_hom_app_hom_app hP F f

/-- For the translation shift of a full subcategory and `v = 0`, the comparison `F ≅ F⟦v⟧` is given
by the maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorZero'_inv_app_hom_app {v d : Γ}
    (h : v = 0) (f : d ⟶ d + v) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorZero' P.FullSubcategory v h).inv.app F).hom.app d = F.obj.map f := by
  subst h
  rw [shiftFunctorZero'_eq_shiftFunctorZero]
  exact fullSubcategoryTranslationShift_shiftFunctorZero_inv_app_hom_app hP F f

/-- For the translation shift of a full subcategory and `v + w = u`, the comparison
`F⟦u⟧ ≅ F⟦v⟧⟦w⟧` is given by the maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorAdd'_hom_app_hom_app {v w u d : Γ}
    (h : v + w = u) (f : d + u ⟶ d + w + v) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorAdd' P.FullSubcategory v w u h).hom.app F).hom.app d = F.obj.map f := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact fullSubcategoryTranslationShift_shiftFunctorAdd_hom_app_hom_app hP F f

/-- For the translation shift of a full subcategory and `v + w = u`, the comparison
`F⟦v⟧⟦w⟧ ≅ F⟦u⟧` is given by the maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorAdd'_inv_app_hom_app {v w u d : Γ}
    (h : v + w = u) (f : d + w + v ⟶ d + u) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorAdd' P.FullSubcategory v w u h).inv.app F).hom.app d = F.obj.map f := by
  subst h
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact fullSubcategoryTranslationShift_shiftFunctorAdd_inv_app_hom_app hP F f

/-- For the translation shift of a full subcategory and `v + w = 0`, the comparison `F⟦v⟧⟦w⟧ ≅ F` is
given by the maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorCompIsoId_hom_app_hom_app {v w d : Γ}
    (h : v + w = 0) (f : d + w + v ⟶ d) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorCompIsoId P.FullSubcategory v w h).hom.app F).hom.app d = F.obj.map f := by
  let g : d + 0 ⟶ d := eqToHom (add_zero d)
  rw [← F.obj.map_comp_map_eq (f ≫ inv g) g f,
    ← fullSubcategoryTranslationShift_shiftFunctorAdd'_inv_app_hom_app hP F h,
    ← fullSubcategoryTranslationShift_shiftFunctorZero_hom_app_hom_app hP F g]
  -- `shiftFunctorCompIsoId` is defined as this composite.
  rfl

/-- For the translation shift of a full subcategory and `v + w = 0`, the comparison `F ≅ F⟦v⟧⟦w⟧` is
given by the maps of `F`. -/
theorem fullSubcategoryTranslationShift_shiftFunctorCompIsoId_inv_app_hom_app {v w d : Γ}
    (h : v + w = 0) (f : d ⟶ d + w + v) :
    letI := fullSubcategoryTranslationShift hP
    ((shiftFunctorCompIsoId P.FullSubcategory v w h).inv.app F).hom.app d = F.obj.map f := by
  let g : d ⟶ d + 0 := eqToHom (add_zero d).symm
  rw [← F.obj.map_comp_map_eq g (inv g ≫ f) f,
    ← fullSubcategoryTranslationShift_shiftFunctorAdd'_hom_app_hom_app hP F h,
    ← fullSubcategoryTranslationShift_shiftFunctorZero_inv_app_hom_app hP F g]
  -- `shiftFunctorCompIsoId` is defined as the inverse of this composite.
  rfl

end FullSubcategory

end TauCeti.Shift
