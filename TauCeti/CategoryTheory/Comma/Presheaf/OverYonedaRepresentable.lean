/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda

/-!
# Representability of presheaves over a representable presheaf

Presheaves of types on `C` over `yoneda.obj S` are the same as presheaves on `Over S`
(`TauCeti.overYonedaEquivPresheafOver`). This file translates statements about a morphism of
presheaves `f : F ⟶ yoneda.obj S` being representable into statements about the attached presheaf on
`Over S` being representable.

## Main results

* `CategoryTheory.IsPullback.representableByOverMap`: if the base change of `f` along `q : T ⟶ S` is
  represented by `X ⟶ T`, then the restriction to `Over T` of the presheaf attached to `f` is
  represented by `X`.
* `CategoryTheory.Functor.RepresentableBy.presheaf_of_hom_mem`: if the presheaf attached to `f` is
  represented by an object over `S` whose structure morphism is in `P`, then `f` is representable
  with base changes in `P`.
-/

public section

universe v u

open CategoryTheory Limits Opposite OverPresheafAux TauCeti

variable {C : Type u} [Category.{v} C] {S T : C}

/-- If the base change of a morphism of presheaves `f : F ⟶ yoneda.obj S` along `q : T ⟶ S` is
represented by `X`, then the restriction to `Over T` of the presheaf on `Over S` attached to `f` is
represented by `X`. -/
noncomputable def CategoryTheory.IsPullback.representableByOverMap {F : Cᵒᵖ ⥤ Type v}
    {f : F ⟶ yoneda.obj S} {q : T ⟶ S} {X : C} {fst : yoneda.obj X ⟶ F} {snd : X ⟶ T}
    (h : IsPullback fst (yoneda.map snd) f (yoneda.map q)) :
    ((Over.map q).op ⋙ (overYonedaEquivPresheafOver S).functor.obj (Over.mk f)).RepresentableBy
      (Over.mk snd) where
  homEquiv {Z} := Equiv.ofBijective
    (fun φ ↦ (⟨yonedaEquiv (yoneda.map φ.left ≫ fst), .of_arrow (by
      have h' : φ.left ≫ snd = Z.hom := Over.w φ
      rw [Category.assoc, h.w, ← Functor.map_comp_assoc, h', ← Functor.map_comp]
      rfl)⟩ : OverArrows f (yoneda.map ((Over.map q).obj Z).hom)))
    ⟨fun φ ψ hφ ↦ by
      ext
      apply yoneda.map_injective
      refine h.hom_ext (yonedaEquiv.injective (congrArg OverArrows.val hφ)) ?_
      have h₁ : φ.left ≫ snd = Z.hom := Over.w φ
      have h₂ : ψ.left ≫ snd = Z.hom := Over.w ψ
      rw [← Functor.map_comp, ← Functor.map_comp, h₁, h₂],
    fun u ↦ by
      let u : OverArrows f (yoneda.map (Z.hom ≫ q)) := u
      have hu : yonedaEquiv.symm u.val ≫ f = yoneda.map Z.hom ≫ yoneda.map q := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← Functor.map_comp]
        exact u.app_val
      refine ⟨Over.homMk (yoneda.preimage (h.lift _ _ hu)) (yoneda.map_injective ?_), ?_⟩
      · rw [Functor.map_comp, Functor.map_preimage]
        exact h.lift_snd _ _ _
      · apply OverArrows.ext
        change yonedaEquiv (yoneda.map (yoneda.preimage (h.lift _ _ hu)) ≫ fst) = u.val
        rw [Functor.map_preimage, h.lift_fst, Equiv.apply_symm_apply]⟩
  homEquiv_comp {Z Z'} g φ := by
    apply OverArrows.ext
    change yonedaEquiv (yoneda.map (g ≫ φ).left ≫ fst) =
      F.map g.left.op (yonedaEquiv (yoneda.map φ.left ≫ fst))
    rw [yonedaEquiv_naturality, Over.comp_left, Functor.map_comp, Category.assoc]

/-- The section of `F` attached by `representableByOverMap` to a morphism `φ` from `Z` to `X` over
`T` corresponds, by the Yoneda lemma, to the composite of `φ` with `yoneda.obj X ⟶ F`. -/
@[simp]
theorem CategoryTheory.IsPullback.representableByOverMap_homEquiv_val {F : Cᵒᵖ ⥤ Type v}
    {f : F ⟶ yoneda.obj S} {q : T ⟶ S} {X : C} {fst : yoneda.obj X ⟶ F} {snd : X ⟶ T}
    (h : IsPullback fst (yoneda.map snd) f (yoneda.map q)) {Z : Over T} (φ : Z ⟶ Over.mk snd) :
    OverArrows.val (h.representableByOverMap.homEquiv φ) =
      yonedaEquiv (yoneda.map φ.left ≫ fst) :=
  (rfl)

/-- If the presheaf on `Over S` attached to `f : F ⟶ yoneda.obj S` is represented by an object `X`
over `S` whose structure morphism is in a class `P` stable under base change, then `f` is
representable with base changes in `P`. -/
theorem CategoryTheory.Functor.RepresentableBy.presheaf_of_hom_mem [HasPullbacks C]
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
