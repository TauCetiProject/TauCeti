/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti Authors
-/
module

public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.GroupTheory.DoubleCoset.TwoSided

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Two-sided action groupoids as categorical pullbacks

Let `F : A ⥤ D` and `G : B ⥤ D` be functors and `e : F.obj X ≅ G.obj Y` an isomorphism. The group
`Aut Y × Aut X` acts on `Aut (F.obj X)` by `(h₁, h₂) • g = (e ≫ G(h₁) ≫ e⁻¹) * g * F(h₂)⁻¹`. When
every endomorphism of `X` and every endomorphism of `Y` is invertible, for example when `A` and `B`
are groupoids, the action groupoid of this action is equivalent to the full subcategory of the
categorical pullback of `F` and `G` on the triples `(M, N, φ : F.obj M ≅ G.obj N)` with `M`
isomorphic to `X` and `N` isomorphic to `Y`.

For `G = F`, `Y = X` and `e` the identity, this is the double action
`(h₁, h₂) • g = F(h₁) * g * F(h₂)⁻¹`. It describes modifications of objects isomorphic to `X`
without choosing trivializations, for example pairs of lattices with an isomorphism after extension
of scalars.

## Main definitions

* `CategoryTheory.Functor.isoClassPullback`: the triples whose two objects are isomorphic to `X`
  and to `Y`.
* `CategoryTheory.Functor.actionCategoryToIsoClassPullback`: the functor from the action groupoid
  to these triples, which sends `g` to `(X, Y, g ≫ e)`.
* `CategoryTheory.Functor.actionCategoryEquivalenceIsoClassPullback`: this functor is an
  equivalence when all endomorphisms of `X` and of `Y` are invertible.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.1,
  for the local Hecke stack as a double quotient.
* The forward functor uses `CategoricalPullback.patchingFunctor` and `ObjectProperty.lift`.
-/

public section

namespace CategoryTheory.Functor

open CategoryTheory.Limits TauCeti

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] (F : A ⥤ D) (G : B ⥤ D)

/-- The objects `(M, N, φ)` of the categorical pullback of `F` and `G` for which `M` is isomorphic
to `X` and `N` is isomorphic to `Y`. -/
def isoClassPullback (X : A) (Y : B) : ObjectProperty (CategoricalPullback F G) :=
  fun p ↦ Nonempty (p.fst ≅ X) ∧ Nonempty (p.snd ≅ Y)

@[simp]
lemma isoClassPullback_iff (X : A) (Y : B) (p : CategoricalPullback F G) :
    isoClassPullback F G X Y p ↔ Nonempty (p.fst ≅ X) ∧ Nonempty (p.snd ≅ Y) :=
  Iff.rfl

variable {X : A} {Y : B} (e : F.obj X ≅ G.obj Y)

/-- A pair `(h₁, h₂)` moves `g` to `g'` under the two-sided action exactly when `h₂` and `h₁` are
the components of a morphism from `(X, Y, g ≫ e)` to `(X, Y, g' ≫ e)`. -/
private lemma smul_eq_iff (h : Aut Y × Aut X)
    (g g' : TwoSidedAct (e.symm.conjAut.toMonoidHom.comp (G.mapAut Y)) (F.mapAut X)) :
    h • g = g' ↔ F.map h.2.asIso.hom ≫ (g'.val.asIso ≪≫ e).hom =
      (g.val.asIso ≪≫ e).hom ≫ G.map h.1.asIso.hom := by
  rw [TwoSidedAct.ext_iff, TwoSidedAct.val_smul, mul_inv_eq_iff_eq_mul, Aut.ext_iff, Iso.ext_iff,
    ← cancel_mono e.hom, eq_comm]
  simp [Iso.conjAut_apply, -Iso.conjAut_hom]

/-- The functor from the action groupoid of the two-sided action of `Aut Y × Aut X` on
`Aut (F.obj X)` to the triples whose two objects are isomorphic to `X` and to `Y`. It sends `g` to
`(X, Y, g ≫ e)` and `(h₁, h₂)` to the morphism with components `h₂` and `h₁`. -/
def actionCategoryToIsoClassPullback :
    ActionCategory (Aut Y × Aut X)
        (TwoSidedAct (e.symm.conjAut.toMonoidHom.comp (G.mapAut Y)) (F.mapAut X)) ⥤
      (isoClassPullback F G X Y).FullSubcategory := by
  let P : ActionCategory (Aut Y × Aut X)
      (TwoSidedAct (e.symm.conjAut.toMonoidHom.comp (G.mapAut Y)) (F.mapAut X)) ⥤ A :=
    ActionCategory.π _ _ ⋙
      SingleObj.functor ((Aut.toEnd (X := X)).comp (MonoidHom.snd (Aut Y) (Aut X)))
  let Q : ActionCategory (Aut Y × Aut X)
      (TwoSidedAct (e.symm.conjAut.toMonoidHom.comp (G.mapAut Y)) (F.mapAut X)) ⥤ B :=
    ActionCategory.π _ _ ⋙
      SingleObj.functor ((Aut.toEnd (X := Y)).comp (MonoidHom.fst (Aut Y) (Aut X)))
  let α : P ⋙ F ≅ Q ⋙ G :=
    NatIso.ofComponents (fun g ↦ g.back.val.asIso ≪≫ e)
      (fun f ↦ (smul_eq_iff F G e _ _ _).mp f.map_val)
  exact (isoClassPullback F G X Y).lift (CategoricalPullback.patchingFunctor α)
    (fun _ ↦ ⟨⟨Iso.refl X⟩, ⟨Iso.refl Y⟩⟩)

variable {a b : ActionCategory (Aut Y × Aut X)
  (TwoSidedAct (e.symm.conjAut.toMonoidHom.comp (G.mapAut Y)) (F.mapAut X))}

@[simp]
lemma actionCategoryToIsoClassPullback_obj_obj :
    ((actionCategoryToIsoClassPullback F G e).obj a).obj = ⟨X, Y, a.back.val.asIso ≪≫ e⟩ :=
  (rfl)

-- In this file the functor unfolds, so the endpoints of the components are `X` and `Y` themselves.
private lemma map_hom_fst_aux (f : a ⟶ b) :
    ((actionCategoryToIsoClassPullback F G e).map f).hom.fst = f.hom.2.asIso.hom :=
  rfl

private lemma map_hom_snd_aux (f : a ⟶ b) :
    ((actionCategoryToIsoClassPullback F G e).map f).hom.snd = f.hom.1.asIso.hom :=
  rfl

/-- The first component of the image of `(h₁, h₂)` is `h₂`. The transports along
`actionCategoryToIsoClassPullback_obj_obj` are identities. -/
@[simp]
lemma actionCategoryToIsoClassPullback_map_hom_fst (f : a ⟶ b) :
    ((actionCategoryToIsoClassPullback F G e).map f).hom.fst =
      eqToHom (by simp) ≫ f.hom.2.asIso.hom ≫ eqToHom (by simp) :=
  (map_hom_fst_aux F G e f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The second component of the image of `(h₁, h₂)` is `h₁`. The transports along
`actionCategoryToIsoClassPullback_obj_obj` are identities. -/
@[simp]
lemma actionCategoryToIsoClassPullback_map_hom_snd (f : a ⟶ b) :
    ((actionCategoryToIsoClassPullback F G e).map f).hom.snd =
      eqToHom (by simp) ≫ f.hom.1.asIso.hom ≫ eqToHom (by simp) :=
  (map_hom_snd_aux F G e f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

instance : (actionCategoryToIsoClassPullback F G e).Faithful where
  map_injective {a b} f f' h := by
    refine Functor.Elements.hom_ext (Prod.ext (Aut.ext (Iso.ext ?_)) (Aut.ext (Iso.ext ?_)))
    · rw [← map_hom_snd_aux F G e f, h, map_hom_snd_aux]
    · rw [← map_hom_fst_aux F G e f, h, map_hom_fst_aux]

instance [∀ f : X ⟶ X, IsIso f] [∀ f : Y ⟶ Y, IsIso f] :
    (actionCategoryToIsoClassPullback F G e).Full where
  map_surjective {a b} k := by
    -- By the value of the functor on objects, the components of `k` are endomorphisms.
    let h₁ : Aut Y := .of (asIso (show Y ⟶ Y from k.hom.snd))
    let h₂ : Aut X := .of (asIso (show X ⟶ X from k.hom.fst))
    refine ⟨Functor.Elements.homMk (h₁, h₂) ((smul_eq_iff F G e _ _ _).mpr k.hom.w), ?_⟩
    ext
    · exact map_hom_fst_aux F G e _
    · exact map_hom_snd_aux F G e _

instance : (actionCategoryToIsoClassPullback F G e).EssSurj where
  mem_essImage := by
    rintro ⟨p, ⟨e₁⟩, ⟨e₂⟩⟩
    let g : TwoSidedAct (e.symm.conjAut.toMonoidHom.comp (G.mapAut Y)) (F.mapAut X) :=
      ⟨.of (F.mapIso e₁.symm ≪≫ p.iso ≪≫ G.mapIso e₂ ≪≫ e.symm)⟩
    obtain ⟨a, ha⟩ : ∃ a : ActionCategory (Aut Y × Aut X)
        (TwoSidedAct (e.symm.conjAut.toMonoidHom.comp (G.mapAut Y)) (F.mapAut X)), a.back = g :=
      ⟨ActionCategory.objEquiv _ _ g, ActionCategory.coe_back g⟩
    have w : F.map e₁.symm.hom ≫ p.iso.hom =
        (a.back.val.asIso ≪≫ e).hom ≫ G.map e₂.symm.hom := by
      rw [ha]
      simp [g, ← G.map_comp]
    exact ⟨a, ⟨ObjectProperty.isoMk _
      (eqToIso (actionCategoryToIsoClassPullback_obj_obj F G e) ≪≫
        CategoricalPullback.mkIso e₁.symm e₂.symm w)⟩⟩

instance [∀ f : X ⟶ X, IsIso f] [∀ f : Y ⟶ Y, IsIso f] :
    (actionCategoryToIsoClassPullback F G e).IsEquivalence where

/-- Let `e : F.obj X ≅ G.obj Y` be an isomorphism, and let all endomorphisms of `X` and of `Y` be
invertible. Then the action groupoid of the two-sided action of `Aut Y × Aut X` on `Aut (F.obj X)`
is equivalent to the triples `(M, N, φ : F.obj M ≅ G.obj N)` with `M` isomorphic to `X` and `N`
isomorphic to `Y`. -/
noncomputable def actionCategoryEquivalenceIsoClassPullback
    [∀ f : X ⟶ X, IsIso f] [∀ f : Y ⟶ Y, IsIso f] :
    ActionCategory (Aut Y × Aut X)
        (TwoSidedAct (e.symm.conjAut.toMonoidHom.comp (G.mapAut Y)) (F.mapAut X)) ≌
      (isoClassPullback F G X Y).FullSubcategory :=
  (actionCategoryToIsoClassPullback F G e).asEquivalence

@[simp]
lemma actionCategoryEquivalenceIsoClassPullback_functor
    [∀ f : X ⟶ X, IsIso f] [∀ f : Y ⟶ Y, IsIso f] :
    (actionCategoryEquivalenceIsoClassPullback F G e).functor =
      actionCategoryToIsoClassPullback F G e :=
  (rfl)

end CategoryTheory.Functor
