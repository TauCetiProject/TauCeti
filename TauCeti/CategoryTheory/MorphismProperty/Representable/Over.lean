/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Comma.Presheaf.Over.Yoneda
public import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic

/-!
# Relative representability over a base

For a fully faithful `F : C ⥤ D` and `X : C`, a morphism of `Over (F.obj X)` is relatively
representable with respect to `Over.post F : Over X ⥤ Over (F.obj X)` exactly when its underlying
morphism of `D` is relatively representable with respect to `F`.

Together with the equivalence `TauCeti.overYonedaEquivPresheafOver X` between presheaves over
`yoneda.obj X` and presheaves on `Over X`, and the invariance of relative representability under
an equivalence of target categories
(`CategoryTheory.Functor.relativelyRepresentable_equivalence_map_iff`), these show that a morphism
of presheaves over `yoneda.obj X` is representable (with base changes in a class `P`) exactly when
the corresponding morphism of presheaves on `Over X` is representable by objects of `Over X`
(with base changes whose underlying morphisms are in `P`).

## Main results

* `CategoryTheory.Functor.relativelyRepresentable_overPost_iff` and
  `CategoryTheory.MorphismProperty.relative_overPost_iff`: relative representability with respect
  to `Over.post F` is relative representability of the underlying morphism.
* `CategoryTheory.Over.relativelyRepresentable_overYonedaEquivPresheafOver_map_iff` and
  `CategoryTheory.MorphismProperty.presheaf_overYonedaEquivPresheafOver_map_iff`: the case of
  presheaves over a representable presheaf.
* `CategoryTheory.IsPullback.representableByOverMap`: if the base change of
  `f : F ⟶ yoneda.obj S` along `q : T ⟶ S` is represented by `X ⟶ T`, then the restriction to
  `Over T` of the presheaf attached to `f` is represented by `X`.
* `CategoryTheory.Functor.RepresentableBy.presheaf_of_hom_mem`: if the presheaf on `Over S`
  attached to `f` is represented by an object over `S` whose structure morphism is in `P`, then
  `f` is representable with base changes in `P`.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

section Over

variable {F : C ⥤ D} [F.Full] {X : C}

/-- Relative representability with respect to `Over.post F` of a morphism of `Over (F.obj X)` is
relative representability of the underlying morphism with respect to `F`. -/
theorem Functor.relativelyRepresentable_overPost_iff {A B : Over (F.obj X)} (f : A ⟶ B) :
    (Over.post F).relativelyRepresentable f ↔ F.relativelyRepresentable f.left := by
  constructor
  · intro h a g
    obtain ⟨b, snd, fst, hb⟩ := h (Over.postHomMk g)
    exact ⟨b.left, snd.left, fst.left, (isPullback_overPost_iff F).1 hb⟩
  · intro h a g
    obtain ⟨b, snd, fst, hb⟩ := h g.left
    exact ⟨_, _, _, hb.overPost_homMk⟩

/-- For a morphism property `P` of `C`, the relative property with respect to `Over.post F` of
the inverse image of `P` in `Over X` holds for a morphism of `Over (F.obj X)` exactly when
`P.relative F` holds for its underlying morphism. -/
theorem MorphismProperty.relative_overPost_iff (P : MorphismProperty C) {A B : Over (F.obj X)}
    (f : A ⟶ B) :
    (P.inverseImage (Over.forget X)).relative (Over.post F) f ↔ P.relative F f.left := by
  refine and_congr (Functor.relativelyRepresentable_overPost_iff f) ⟨?_, ?_⟩
  · intro h a b g fst snd hb
    exact h (Over.postHomMk g) _ _
      (IsPullback.overPost_homMk (g := Over.postHomMk g) (snd := snd) hb)
  · intro h a b g fst snd hb
    exact h g.left fst.left snd.left ((isPullback_overPost_iff F).1 hb)

end Over

end CategoryTheory

open CategoryTheory

namespace TauCeti

variable {C : Type u₁} [Category.{v₁} C] {X : C}

/-- A morphism of presheaves over `yoneda.obj X` is representable exactly when the corresponding
morphism of presheaves on `Over X` is representable by objects of `Over X`. -/
theorem _root_.CategoryTheory.Over.relativelyRepresentable_overYonedaEquivPresheafOver_map_iff
    {A B : Over (yoneda.obj X)} (f : A ⟶ B) :
    yoneda.relativelyRepresentable ((overYonedaEquivPresheafOver X).functor.map f) ↔
      yoneda.relativelyRepresentable f.left :=
  (Functor.relativelyRepresentable_equivalence_map_iff
    (overYonedaEquivPresheafOverYonedaIso X) f).trans
      (Functor.relativelyRepresentable_overPost_iff f)

/-- A morphism of presheaves over `yoneda.obj X` is representable with base changes in `P`
exactly when the corresponding morphism of presheaves on `Over X` is representable by objects of
`Over X` with base changes whose underlying morphisms are in `P`. -/
theorem _root_.CategoryTheory.MorphismProperty.presheaf_overYonedaEquivPresheafOver_map_iff
    (P : MorphismProperty C) {A B : Over (yoneda.obj X)} (f : A ⟶ B) :
    (P.inverseImage (Over.forget X)).presheaf ((overYonedaEquivPresheafOver X).functor.map f) ↔
      P.presheaf f.left :=
  (MorphismProperty.relative_equivalence_map_iff
    (overYonedaEquivPresheafOverYonedaIso X) _ f).trans
      (MorphismProperty.relative_overPost_iff P f)

/-- A morphism from a representable presheaf on `Over X` is representable by objects of
`Over X` exactly when the underlying morphism of presheaves on `C` of the corresponding morphism
over `yoneda.obj X` is representable. -/
theorem _root_.CategoryTheory.Over.relativelyRepresentable_overYonedaEquivPresheafOverHomEquiv_iff
    {Y : Over X} {F : Over (yoneda.obj X)} (g : Over.mk (yoneda.map Y.hom) ⟶ F) :
    yoneda.relativelyRepresentable (Over.overYonedaEquivPresheafOverHomEquiv Y F g) ↔
      yoneda.relativelyRepresentable g.left := by
  rw [Over.overYonedaEquivPresheafOverHomEquiv_apply]
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).trans
    (Over.relativelyRepresentable_overYonedaEquivPresheafOver_map_iff g)

/-- A morphism from a representable presheaf on `Over X` is representable with base changes
whose underlying morphisms are in `P` exactly when the underlying morphism of presheaves on `C`
of the corresponding morphism over `yoneda.obj X` is representable with base changes in `P`. -/
theorem _root_.CategoryTheory.MorphismProperty.presheaf_overYonedaEquivPresheafOverHomEquiv_iff
    (P : MorphismProperty C) {Y : Over X}
    {F : Over (yoneda.obj X)} (g : Over.mk (yoneda.map Y.hom) ⟶ F) :
    (P.inverseImage (Over.forget X)).presheaf (Over.overYonedaEquivPresheafOverHomEquiv Y F g) ↔
      P.presheaf g.left := by
  rw [Over.overYonedaEquivPresheafOverHomEquiv_apply]
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).trans
    (P.presheaf_overYonedaEquivPresheafOver_map_iff g)

end TauCeti

namespace CategoryTheory

open Limits Opposite OverPresheafAux TauCeti

variable {C : Type u₁} [Category.{v₁} C] {S T : C}

/-- If the base change of a morphism of presheaves `f : F ⟶ yoneda.obj S` along `q : T ⟶ S` is
represented by `X`, then the restriction to `Over T` of the presheaf on `Over S` attached to `f` is
represented by `X`. -/
noncomputable def IsPullback.representableByOverMap {F : Cᵒᵖ ⥤ Type v₁}
    {f : F ⟶ yoneda.obj S} {q : T ⟶ S} {X : C} {fst : yoneda.obj X ⟶ F} {snd : X ⟶ T}
    (h : IsPullback fst (yoneda.map snd) f (yoneda.map q)) :
    ((Over.map q).op ⋙ (overYonedaEquivPresheafOver S).functor.obj (Over.mk f)).RepresentableBy
      (Over.mk snd) where
  homEquiv {Z} := Equiv.ofBijective
    (fun φ ↦ (⟨yonedaEquiv (yoneda.map φ.left ≫ fst), .of_arrow (by
      have h' : φ.left ≫ snd = Z.hom := Over.w φ
      rw [Category.assoc, h.w, ← Functor.map_comp_assoc, h', ← Functor.map_comp,
        Over.map_obj_hom])⟩ : OverArrows f (yoneda.map ((Over.map q).obj Z).hom)))
    ⟨fun φ ψ hφ ↦ by
      ext
      apply yoneda.map_injective
      refine h.hom_ext (yonedaEquiv.injective (congrArg OverArrows.val hφ)) ?_
      have h₁ : φ.left ≫ snd = Z.hom := Over.w φ
      have h₂ : ψ.left ≫ snd = Z.hom := Over.w ψ
      rw [← Functor.map_comp, ← Functor.map_comp, h₁, h₂],
    fun u ↦ by
      -- The value of the presheaf at `Z` is `OverArrows f (yoneda.map (Z.hom ≫ q))` by
      -- definition (`overYonedaEquivPresheafOver_functor_obj_obj`, `Over.map_obj_hom`); `u` is
      -- given that type so that its value can be used.
      let u : OverArrows f (yoneda.map (Z.hom ≫ q)) := u
      have hu : yonedaEquiv.symm u.val ≫ f = yoneda.map Z.hom ≫ yoneda.map q := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← Functor.map_comp]
        exact u.app_val
      refine ⟨Over.homMk (yoneda.preimage (h.lift _ _ hu)) (yoneda.map_injective ?_), ?_⟩
      · rw [Functor.map_comp, Functor.map_preimage]
        exact h.lift_snd _ _ _
      · apply OverArrows.ext
        -- The value of `homEquiv` at a morphism is the section built above, by definition.
        change yonedaEquiv (yoneda.map (yoneda.preimage (h.lift _ _ hu)) ≫ fst) = u.val
        rw [Functor.map_preimage, h.lift_fst, Equiv.apply_symm_apply]⟩
  homEquiv_comp {Z Z'} g φ := by
    apply OverArrows.ext
    -- The presheaf acts on `OverArrows` by `OverArrows.map₂`
    -- (`overYonedaEquivPresheafOver_functor_obj_map`), whose value is the action of `F`. Rewriting
    -- with these lemmas leaves terms that `rw` cannot typecheck, because the type of `homEquiv` is
    -- only definitionally a type of `OverArrows`; so the values are compared after unfolding.
    change yonedaEquiv (yoneda.map (g ≫ φ).left ≫ fst) =
      F.map g.left.op (yonedaEquiv (yoneda.map φ.left ≫ fst))
    rw [yonedaEquiv_naturality, Over.comp_left, Functor.map_comp, Category.assoc]

/-- The section of `F` attached by `representableByOverMap` to a morphism `φ` from `Z` to `X` over
`T` corresponds, by the Yoneda lemma, to the composite of `φ` with `yoneda.obj X ⟶ F`. -/
theorem IsPullback.representableByOverMap_homEquiv_val {F : Cᵒᵖ ⥤ Type v₁}
    {f : F ⟶ yoneda.obj S} {q : T ⟶ S} {X : C} {fst : yoneda.obj X ⟶ F} {snd : X ⟶ T}
    (h : IsPullback fst (yoneda.map snd) f (yoneda.map q)) {Z : Over T} (φ : Z ⟶ Over.mk snd) :
    OverArrows.val (h.representableByOverMap.homEquiv φ) =
      yonedaEquiv (yoneda.map φ.left ≫ fst) :=
  (rfl)

/-- If the presheaf on `Over S` attached to `f : F ⟶ yoneda.obj S` is represented by an object `X`
over `S` whose structure morphism is in a class `P` stable under base change, then `f` is
representable with base changes in `P`. -/
theorem Functor.RepresentableBy.presheaf_of_hom_mem [HasPullbacks C]
    {F : Over (yoneda.obj S)} {X : Over S}
    (e : ((overYonedaEquivPresheafOver S).functor.obj F).RepresentableBy X)
    (P : MorphismProperty C) [P.IsStableUnderBaseChange] (hX : P X.hom) : P.presheaf F.hom := by
  let g : Over.mk (yoneda.map X.hom) ⟶ F :=
    (Over.overYonedaEquivPresheafOverHomEquiv X F).symm e.toIso.hom
  have : IsIso ((overYonedaEquivPresheafOver S).functor.map g) := by
    dsimp only [g]
    rw [Over.overYonedaEquivPresheafOverHomEquiv_symm_apply, Functor.map_preimage]
    infer_instance
  have : IsIso g := isIso_of_reflects_iso g (overYonedaEquivPresheafOver S).functor
  have : IsIso g.left := inferInstanceAs (IsIso ((Over.forget _).map g))
  rw [← MorphismProperty.cancel_left_of_respectsIso P.presheaf g.left, Over.w g]
  exact MorphismProperty.relative_map hX

end CategoryTheory
