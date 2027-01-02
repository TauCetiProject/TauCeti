/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal
public import TauCeti.CategoryTheory.Sites.Descent.Monoidal
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Pullback

/-!
# Tensor products of representations

Let `F` be a monoidal pseudofunctor to `Cat` (`CategoryTheory.Pseudofunctor.IsMonoidal`) and let `G`
be a presheaf of groups on `Over S`. The representations of `G` in `F` form a monoidal category: on
each pullback of `V ⊗ W`, a section acts by the tensor of the two actions conjugated by the
pullback tensor comparison. It acts by the identity on the unit. The functor forgetting the
action is strong monoidal.

## Main results

* `CategoryTheory.Pseudofunctor.Representation.monoidalCategory`: tensor products of
  representations, with `CategoryTheory.Pseudofunctor.Representation.tensorObj_action_hom` for the
  action.
* `CategoryTheory.Pseudofunctor.Representation.monoidalForget`: the functor forgetting the action is
  strong monoidal.
* `CategoryTheory.Pseudofunctor.Representation.pullHom_δ_comp_tensorHom_comp_μ_comp_action_hom`: if
  a section carries one pair of morphisms to another, then it carries the tensor product of the
  first pair to that of the second.
* `CategoryTheory.Pseudofunctor.Representation.monoidalPullback`: pullback along a base morphism
  and a compatible homomorphism of presheaves of groups is strong monoidal.

The diagonal action is adapted from Richard Eager's unpublished Lean formalization of
Grassmannians. The equivariance proofs use the monoidal structure on categorical pullbacks,
following the Tau Ceti contributors' `CategoryTheory.Inserter.IsoInserter`.
The forgetful functor API follows Kim Morrison's
`Mathlib.CategoryTheory.Action.Monoidal` for a fixed monoid.
Here each pullback has its own group of sections. We use Kim Morrison's monoidal
transport construction as in the Tau Ceti contributors' `EquivariantObject`.
-/

public noncomputable section

universe v v' u u'

open CategoryTheory Bicategory Opposite MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor.Representation

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C}
  {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}}

open scoped Limits.CategoricalPullback

-- The two components agree, so a square in the pullback expresses equivariance at g.
private abbrev actionDiagonal (V : F.Representation G) {Y : C} (q : Y ⟶ S)
    (g : G.obj (op (Over.mk q))) :
    (F.map q.op.toLoc).toFunctor ⊡ (F.map q.op.toLoc).toFunctor :=
  ⟨V.obj, V.obj, V.action q g⟩

private abbrev actionDiagonalMap {V W : F.Representation G} (φ : V ⟶ W) {Y : C} (q : Y ⟶ S)
    (g : G.obj (op (Over.mk q))) : actionDiagonal V q g ⟶ actionDiagonal W q g :=
  ⟨φ.hom, φ.hom, (φ.comm q g).symm⟩

variable [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]

open Limits.CategoricalPullback in
/-- A section acts diagonally via the pullback tensor comparison on a tensor product of
representations and trivially on the unit. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (F.Representation G) where
  tensorObj V W := ofAction (V.obj ⊗ W.obj) (fun _ q g ↦ (μIso _ _ _).symm ≪≫
    (V.action q g ⊗ᵢ W.action q g) ≪≫ μIso _ _ _)
    (by intros; ext; simp) (fun _ _ _ _ _ _ _ ↦ by simp)
  tensorUnit := ofAction (𝟙_ _) (fun _ _ _ ↦ Iso.refl _) (by simp) (by simp)
  tensorHom φ ψ :=
    { hom := φ.hom ⊗ₘ ψ.hom
      comm _ q g := by
        rw [ofAction_action, ofAction_action]
        have h := (actionDiagonalMap φ q g ⊗ₘ actionDiagonalMap ψ q g).w
        simp only [tensorObj_iso, tensorHom_fst, tensorHom_snd] at h
        exact h.symm }
  whiskerLeft V _ _ ψ :=
    { hom := V.obj ◁ ψ.hom
      comm _ q g := by
        rw [ofAction_action, ofAction_action]
        have h := (actionDiagonal V q g ◁ actionDiagonalMap ψ q g).w
        simp only [tensorObj_iso, whiskerLeft_fst, whiskerLeft_snd] at h
        exact h.symm }
  whiskerRight φ W :=
    { hom := φ.hom ▷ W.obj
      comm _ q g := by
        rw [ofAction_action, ofAction_action]
        have h := (actionDiagonalMap φ q g ▷ actionDiagonal W q g).w
        simp only [tensorObj_iso, whiskerRight_fst, whiskerRight_snd] at h
        exact h.symm }
  associator U V W := isoMk (MonoidalCategory.associator U.obj V.obj W.obj) fun _ q g ↦ by
    simp only [ofAction_action]
    have h := (α_ (actionDiagonal U q g) (actionDiagonal V q g) (actionDiagonal W q g)).hom.w
    simp only [tensorObj_iso, associator_hom_fst, associator_hom_snd] at h
    exact h.symm
  leftUnitor V := isoMk (MonoidalCategory.leftUnitor V.obj) fun _ q g ↦ by
    have h := (λ_ (actionDiagonal V q g)).hom.w
    simp only [tensorObj_iso, tensorUnit_iso, leftUnitor_hom_fst, leftUnitor_hom_snd,
      Iso.trans_hom, Iso.symm_hom, tensorIso_hom, εIso_inv, εIso_hom, η_ε] at h
    rw [ofAction_action, ofAction_action]
    exact h.symm
  rightUnitor V := isoMk (MonoidalCategory.rightUnitor V.obj) fun _ q g ↦ by
    have h := (ρ_ (actionDiagonal V q g)).hom.w
    simp only [tensorObj_iso, tensorUnit_iso, rightUnitor_hom_fst, rightUnitor_hom_snd,
      Iso.trans_hom, Iso.symm_hom, tensorIso_hom, εIso_inv, εIso_hom, η_ε] at h
    rw [ofAction_action, ofAction_action]
    exact h.symm

/-- The object of a tensor product of representations is the tensor product of the objects. -/
@[simp] lemma tensorObj_obj (V W : F.Representation G) : (V ⊗ W).obj = V.obj ⊗ W.obj :=
  rfl

/-- The object of the unit representation is the unit. -/
@[simp] lemma tensorUnit_obj : (𝟙_ (F.Representation G)).obj = 𝟙_ _ :=
  rfl

/-- The action of `g` on the pullback of `V ⊗ W` is the tensor product of its actions on the
pullbacks of `V` and `W`, transported along the pullback tensor comparison. -/
@[simp] lemma tensorObj_action_hom (V W : F.Representation G) ⦃Y : C⦄ (q : Y ⟶ S)
    (g : G.obj (op (Over.mk q))) :
    ((V ⊗ W).action q g).hom = δ (F.map q.op.toLoc).toFunctor V.obj W.obj ≫
      ((V.action q g).hom ⊗ₘ (W.action q g).hom) ≫
        μ (F.map q.op.toLoc).toFunctor V.obj W.obj :=
  congrArg Iso.hom (ofAction_action _ _ _ _ q g)

/-- The inverse action of `g` on the pullback of `V ⊗ W` is the tensor product of its inverse
actions on the pullbacks of `V` and `W`, transported along the pullback tensor comparison. -/
@[simp] lemma tensorObj_action_inv (V W : F.Representation G) ⦃Y : C⦄ (q : Y ⟶ S)
    (g : G.obj (op (Over.mk q))) :
    ((V ⊗ W).action q g).inv = δ (F.map q.op.toLoc).toFunctor V.obj W.obj ≫
      ((V.action q g).inv ⊗ₘ (W.action q g).inv) ≫
        μ (F.map q.op.toLoc).toFunctor V.obj W.obj := by
  simpa only [action_inv, Iso.symm_hom] using tensorObj_action_hom V W q g⁻¹

/-- Every section acts trivially on the unit representation. -/
@[simp] lemma tensorUnit_action ⦃Y : C⦄ (q : Y ⟶ S) (g : G.obj (op (Over.mk q))) :
    (𝟙_ (F.Representation G)).action q g = Iso.refl _ :=
  ofAction_action _ _ _ _ q g

/-- **Tensor products of equivariant identifications.** Let `a₁` and `a₂` be morphisms from the
pullbacks of `M` along `r₁` and `r₂` to those of `V` along `p₁` and `p₂`, and similarly `b₁` and
`b₂` from `N` to `W`. If the action of `g` on `V` takes the restriction of `a₁` along `f₁` to that
of `a₂` along `f₂`, and its action on `W` does the same for `b₁` and `b₂`, then its action on
`V ⊗ W` takes the restriction of `a₁ ⊗ b₁` to that of `a₂ ⊗ b₂`. -/
lemma pullHom_δ_comp_tensorHom_comp_μ_comp_action_hom {T Y X₁ X₂ : C} {r₁ : X₁ ⟶ T} {r₂ : X₂ ⟶ T}
    {p₁ : X₁ ⟶ S} {p₂ : X₂ ⟶ S} (t : Y ⟶ T) (q : Y ⟶ S) (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂)
    (hr₁ : f₁ ≫ r₁ = t) (hr₂ : f₂ ≫ r₂ = t) (hp₁ : f₁ ≫ p₁ = q) (hp₂ : f₂ ≫ p₂ = q)
    (g : G.obj (op (Over.mk q))) {V W : F.Representation G} {M N : F.obj (.mk (op T))}
    {a₁ : (F.map r₁.op.toLoc).toFunctor.obj M ⟶ (F.map p₁.op.toLoc).toFunctor.obj V.obj}
    {a₂ : (F.map r₂.op.toLoc).toFunctor.obj M ⟶ (F.map p₂.op.toLoc).toFunctor.obj V.obj}
    {b₁ : (F.map r₁.op.toLoc).toFunctor.obj N ⟶ (F.map p₁.op.toLoc).toFunctor.obj W.obj}
    {b₂ : (F.map r₂.op.toLoc).toFunctor.obj N ⟶ (F.map p₂.op.toLoc).toFunctor.obj W.obj}
    (ha : pullHom a₁ f₁ t q hr₁ hp₁ ≫ (V.action q g).hom = pullHom a₂ f₂ t q hr₂ hp₂)
    (hb : pullHom b₁ f₁ t q hr₁ hp₁ ≫ (W.action q g).hom = pullHom b₂ f₂ t q hr₂ hp₂) :
    pullHom (δ (F.map r₁.op.toLoc).toFunctor M N ≫ (a₁ ⊗ₘ b₁) ≫
        μ (F.map p₁.op.toLoc).toFunctor V.obj W.obj) f₁ t q hr₁ hp₁ ≫ ((V ⊗ W).action q g).hom =
      pullHom (δ (F.map r₂.op.toLoc).toFunctor M N ≫ (a₂ ⊗ₘ b₂) ≫
        μ (F.map p₂.op.toLoc).toFunctor V.obj W.obj) f₂ t q hr₂ hp₂ := by
  simp [tensorHom_comp_tensorHom_assoc, ha, hb]

/-- The tensor product of morphisms is that of the underlying morphisms. -/
@[simp] lemma tensorHom_hom {V V' W W' : F.Representation G} (φ : V ⟶ V') (ψ : W ⟶ W') :
    (φ ⊗ₘ ψ).hom = φ.hom ⊗ₘ ψ.hom := rfl

/-- Left whiskering is that of the underlying morphisms. -/
@[simp] lemma whiskerLeft_hom (V : F.Representation G) {W W' : F.Representation G}
    (ψ : W ⟶ W') : (V ◁ ψ).hom = V.obj ◁ ψ.hom := rfl

/-- Right whiskering is that of the underlying morphisms. -/
@[simp] lemma whiskerRight_hom {V V' : F.Representation G} (φ : V ⟶ V')
    (W : F.Representation G) : (φ ▷ W).hom = φ.hom ▷ W.obj := rfl

/-- The associator is that of the underlying objects. -/
@[simp] lemma associator_hom_hom (V₁ V₂ V₃ : F.Representation G) :
    (α_ V₁ V₂ V₃).hom.hom = (α_ V₁.obj V₂.obj V₃.obj).hom :=
  isoMk_hom_hom _ _

/-- The inverse of the associator is that of the underlying objects. -/
@[simp] lemma associator_inv_hom (V₁ V₂ V₃ : F.Representation G) :
    (α_ V₁ V₂ V₃).inv.hom = (α_ V₁.obj V₂.obj V₃.obj).inv :=
  isoMk_inv_hom _ _

/-- The left unitor is that of the underlying object. -/
@[simp] lemma leftUnitor_hom_hom (V : F.Representation G) :
    (λ_ V).hom.hom = (λ_ V.obj).hom :=
  isoMk_hom_hom _ _

/-- The inverse of the left unitor is that of the underlying object. -/
@[simp] lemma leftUnitor_inv_hom (V : F.Representation G) :
    (λ_ V).inv.hom = (λ_ V.obj).inv :=
  isoMk_inv_hom _ _

/-- The right unitor is that of the underlying object. -/
@[simp] lemma rightUnitor_hom_hom (V : F.Representation G) :
    (ρ_ V).hom.hom = (ρ_ V.obj).hom :=
  isoMk_hom_hom _ _

/-- The inverse of the right unitor is that of the underlying object. -/
@[simp] lemma rightUnitor_inv_hom (V : F.Representation G) :
    (ρ_ V).inv.hom = (ρ_ V.obj).inv :=
  isoMk_inv_hom _ _

/-- Representations form a monoidal category under the diagonal action. -/
instance monoidalCategory : MonoidalCategory (F.Representation G) :=
  Monoidal.induced (forget F G)
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      -- Unfold the object map so the endpoints of each identity comparison match.
      whiskerLeft_eq _ _ _ _ := by simp [forget]
      whiskerRight_eq _ _ := by simp [forget]
      tensorHom_eq _ _ := by simp [forget]
      associator_eq _ _ _ := by simp [forget]
      leftUnitor_eq _ := by simp [forget]
      rightUnitor_eq _ := by simp [forget] }

variable (F G) in
/-- The functor forgetting the action is strong monoidal. -/
instance monoidalForget : (forget F G).Monoidal :=
  Monoidal.fromInducedMonoidal (forget F G) _

/-- The unit comparison of the functor forgetting the action is the identity. -/
@[simp] lemma forget_ε : ε (forget F G) = 𝟙 _ := (rfl)

/-- The tensor comparison of the functor forgetting the action is the identity. -/
@[simp] lemma forget_μ (V W : F.Representation G) : μ (forget F G) V W = 𝟙 _ := (rfl)

/-- The inverse unit comparison of the functor forgetting the action is the identity. -/
@[simp] lemma forget_η : η (forget F G) = 𝟙 _ := (rfl)

/-- The inverse tensor comparison of the functor forgetting the action is the identity. -/
@[simp] lemma forget_δ (V W : F.Representation G) : δ (forget F G) V W = 𝟙 _ := (rfl)

section ForgetComp

variable {D : Type*} [Category* D] [MonoidalCategory D] (H : F.obj (.mk (op S)) ⥤ D)

-- `simp` has to try the four lemmas below before `Functor.LaxMonoidal.comp_ε` and its analogues,
-- which also rewrite their left-hand sides. In each proof the source and target of the comparison
-- of `forget F G` agree by definition, so its image under `H` is an identity morphism.

/-- The unit comparison of the functor forgetting the action, followed by `H`, is that of `H`. -/
@[simp high] lemma forget_comp_ε [H.LaxMonoidal] : ε (forget F G ⋙ H) = ε H := by
  rw [Functor.LaxMonoidal.comp_ε, forget_ε]
  exact (congrArg (_ ≫ ·) (H.map_id _)).trans (Category.comp_id _)

/-- The tensor comparison of the functor forgetting the action, followed by `H`, is that of `H`. -/
@[simp high] lemma forget_comp_μ [H.LaxMonoidal] (V W : F.Representation G) :
    μ (forget F G ⋙ H) V W = μ H V.obj W.obj := by
  rw [Functor.LaxMonoidal.comp_μ, forget_μ]
  exact (congrArg (_ ≫ ·) (H.map_id _)).trans (Category.comp_id _)

/-- The oplax unit comparison of the functor forgetting the action, followed by `H`, is that of
`H`. -/
@[simp high] lemma forget_comp_η [H.OplaxMonoidal] : η (forget F G ⋙ H) = η H := by
  rw [Functor.OplaxMonoidal.comp_η, forget_η]
  exact (congrArg (· ≫ _) (H.map_id _)).trans (Category.id_comp _)

/-- The oplax tensor comparison of the functor forgetting the action, followed by `H`, is that of
`H`. -/
@[simp high] lemma forget_comp_δ [H.OplaxMonoidal] (V W : F.Representation G) :
    δ (forget F G ⋙ H) V W = δ H V.obj W.obj := by
  rw [Functor.OplaxMonoidal.comp_δ, forget_δ]
  exact (congrArg (· ≫ _) (H.map_id _)).trans (Category.id_comp _)

end ForgetComp

section Pullback

variable {S' : C} {G' : (Over S')ᵒᵖ ⥤ GrpCat.{v'}} (p : S' ⟶ S)
  (φ : G' ⟶ (Over.map p).op ⋙ G)

/-- The unit representation of `G'` is the pullback of the unit representation of `G`. -/
private def pullbackUnitIso :
    𝟙_ (F.Representation G') ≅ (pullback p φ).obj (𝟙_ (F.Representation G)) :=
  isoMk (εIso (F.map p.op.toLoc).toFunctor) fun Y q g ↦ by
    simp only [pullback_obj_action_hom, overMapCompPresheafHomIso_hom_app_mk,
      tensorUnit_action, Iso.refl_hom, Category.id_comp, Iso.inv_hom_id]
    exact (Category.comp_id _).symm

/-- The pullback of a tensor product of representations is the tensor product of the pullbacks. -/
private def pullbackTensorIso (V W : F.Representation G) :
    (pullback p φ).obj V ⊗ (pullback p φ).obj W ≅ (pullback p φ).obj (V ⊗ W) :=
  isoMk (μIso (F.map p.op.toLoc).toFunctor V.obj W.obj) fun Y q g ↦ by
    rw [tensorObj_action_hom, pullback_obj_action_hom, pullback_obj_action_hom,
      pullback_obj_action_hom]
    rw [overMapCompPresheafHomIso_hom_app_mk, overMapCompPresheafHomIso_hom_app_mk,
      overMapCompPresheafHomIso_hom_app_mk, tensorObj_action_hom]
    simp only [compIso_inv, compIso_hom, μIso_hom, tensorObj_obj, pullback_obj_obj, Category.assoc]
    rw [map_μ_comp_mapComp'_inv_app_assoc, μ_δ_assoc, μ_comp_mapComp'_hom_app]
    simp only [tensorHom_comp_tensorHom_assoc]

@[simp]
private lemma pullbackUnitIso_hom_hom : (pullbackUnitIso (F := F) p φ).hom.hom =
    ε (F.map p.op.toLoc).toFunctor :=
  isoMk_hom_hom _ _

@[simp]
private lemma pullbackTensorIso_hom_hom (V W : F.Representation G) :
    (pullbackTensorIso p φ V W).hom.hom = μ (F.map p.op.toLoc).toFunctor V.obj W.obj :=
  isoMk_hom_hom _ _

/-- **Pullback of representations respects tensor products.** The functor `V ↦ p^* V` from
representations of `G` to representations of `G'` is strong monoidal, with the comparison morphisms
of `F.map p`. -/
@[no_expose]
instance monoidalPullback : (pullback p φ : F.Representation G ⥤ F.Representation G').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := pullbackUnitIso p φ
      μIso := pullbackTensorIso p φ
      μIso_hom_natural_left _ _ := by ext; simp
      μIso_hom_natural_right _ _ := by ext; simp
      associativity _ _ _ := by ext; simp
      left_unitality _ := by ext; simp
      right_unitality _ := by ext; simp }

/-- The unit comparison of the pullback of representations is that of the pullback of objects. -/
@[simp]
lemma pullback_ε_hom : (ε (pullback p φ : F.Representation G ⥤ _)).hom =
    ε (F.map p.op.toLoc).toFunctor :=
  pullbackUnitIso_hom_hom p φ

/-- The tensor comparison of the pullback of representations is that of the pullback of objects. -/
@[simp]
lemma pullback_μ_hom (V W : F.Representation G) : (μ (pullback p φ) V W).hom =
    μ (F.map p.op.toLoc).toFunctor V.obj W.obj :=
  pullbackTensorIso_hom_hom p φ V W

/-- The inverse unit comparison of the pullback of representations is that of the pullback of
objects. -/
@[simp]
lemma pullback_η_hom : (η (pullback p φ : F.Representation G ⥤ _)).hom =
    η (F.map p.op.toLoc).toFunctor :=
  isoMk_inv_hom _ _

/-- The inverse tensor comparison of the pullback of representations is that of the pullback of
objects. -/
@[simp]
lemma pullback_δ_hom (V W : F.Representation G) : (δ (pullback p φ) V W).hom =
    δ (F.map p.op.toLoc).toFunctor V.obj W.obj :=
  isoMk_inv_hom _ _

end Pullback

end CategoryTheory.Pseudofunctor.Representation
