/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Fibre powers of natural transformations between Type-valued functors

For a natural transformation `p : E ⟶ Y` between `Type`-valued functors on `C` and an index type
`J`, `TauCeti.CategoryTheory.Limits.fiberPower p J` sends `A : C` to families `e : J → E.obj A`
with a common image under `p.app A` (the `(m + 1)`-fold Čech fibre power for `J = Fin (m + 1)`).

## Main definitions

* `TauCeti.CategoryTheory.Limits.fiberPower`: the `J`-fold fibre power functor
  `C ⥤ Type (max w w')`.
* `TauCeti.CategoryTheory.Limits.fiberPower.mk`, `TauCeti.CategoryTheory.Limits.fiberPower.val`:
  element constructor and component projection.
* `TauCeti.CategoryTheory.Limits.fiberPower.proj`, `TauCeti.CategoryTheory.Limits.fiberPower.lift`:
  natural projections and universal lift into `fiberPower p J`.
* `TauCeti.CategoryTheory.Limits.fiberPower.reindex`: functorial index reindexing along
  `σ : J' → J`.

## Main results

* `TauCeti.CategoryTheory.Limits.fiberPower.val_condition`,
  `TauCeti.CategoryTheory.Limits.fiberPower.condition`: compatibility of components and projections
  after composing with `p`.
* `TauCeti.CategoryTheory.Limits.fiberPower.lift_proj`,
  `TauCeti.CategoryTheory.Limits.fiberPower.hom_ext`: universal property of `fiberPower`.
* `TauCeti.CategoryTheory.Limits.fiberPower.reindex_id`,
  `TauCeti.CategoryTheory.Limits.fiberPower.reindex_comp`,
  `TauCeti.CategoryTheory.Limits.fiberPower.reindex_proj`: functoriality and projection
  compatibility of reindexing.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.cech`, `New.Variety.cech.proj`).
-/

public section

open CategoryTheory

universe u v w w'

namespace TauCeti.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {E Y : C ⥤ Type w}

/-- The `J`-fold fibre power of `p : E ⟶ Y`, sending `A : C` to families `e : J → E.obj A` whose
entries have a common image under `p.app A`. -/
noncomputable def fiberPower (p : E ⟶ Y) (J : Type w') : C ⥤ Type (max w w') where
  obj A := { e : J → E.obj A // ∀ i j : J, p.app A (e i) = p.app A (e j) }
  map {A A'} g := TypeCat.ofHom fun e ↦
    ⟨fun i ↦ E.map g (e.val i), fun i j ↦ by
      simp [NatTrans.naturality_apply, e.property i j]⟩
  map_id _ := by ext e i; simp
  map_comp _ _ := by ext e i; simp

/-- Construct a section of `fiberPower p J` over `A` from a compatible family `e : J → E.obj A`. -/
noncomputable def fiberPower.mk (p : E ⟶ Y) (J : Type w') {A : C} (e : J → E.obj A)
    (he : ∀ i j : J, p.app A (e i) = p.app A (e j)) : (fiberPower p J).obj A :=
  ⟨e, he⟩

/-- The `j`-th component of a section of `fiberPower p J` over `A`. -/
noncomputable def fiberPower.val {p : E ⟶ Y} {J : Type w'} {A : C} (e : (fiberPower p J).obj A)
    (j : J) : E.obj A :=
  e.val j

@[simp] theorem fiberPower.val_mk (p : E ⟶ Y) (J : Type w') {A : C} (e : J → E.obj A)
    (he : ∀ i j : J, p.app A (e i) = p.app A (e j)) (j : J) :
    fiberPower.val (fiberPower.mk p J e he) j = e j := (rfl)

/-- Any two components of a section of `fiberPower p J` have the same image under `p`. -/
theorem fiberPower.val_condition {p : E ⟶ Y} {J : Type w'} {A : C} (e : (fiberPower p J).obj A)
    (i j : J) : p.app A (fiberPower.val e i) = p.app A (fiberPower.val e j) :=
  e.property i j

/-- Two sections of `fiberPower p J` are equal if all their components agree. -/
@[ext] theorem fiberPower.ext {p : E ⟶ Y} {J : Type w'} {A : C} {e₁ e₂ : (fiberPower p J).obj A}
    (h : ∀ j : J, fiberPower.val e₁ j = fiberPower.val e₂ j) : e₁ = e₂ :=
  Subtype.ext (funext h)

@[simp] theorem fiberPower.val_map (p : E ⟶ Y) (J : Type w') {A A' : C} (g : A ⟶ A')
    (e : (fiberPower p J).obj A) (i : J) :
    fiberPower.val ((fiberPower p J).map g e) i = E.map g (fiberPower.val e i) := (rfl)

/-- The `j`-th projection `fiberPower p J ⟶ E ⋙ uliftFunctor`. -/
noncomputable def fiberPower.proj (p : E ⟶ Y) (J : Type w') (j : J) :
    fiberPower p J ⟶ E ⋙ uliftFunctor.{w'} where
  app _ := TypeCat.ofHom fun e ↦ ULift.up (e.val j)
  naturality _ _ _ := rfl

@[simp] theorem fiberPower.proj_app_down (p : E ⟶ Y) (J : Type w') (j : J) (A : C)
    (e : (fiberPower p J).obj A) :
    ((fiberPower.proj p J j).app A e).down = fiberPower.val e j := (rfl)

/-- All projections from `fiberPower p J` agree after composing with `p`. -/
@[reassoc] theorem fiberPower.condition (p : E ⟶ Y) (J : Type w') (i j : J) :
    fiberPower.proj p J i ≫ Functor.whiskerRight p uliftFunctor.{w'} =
      fiberPower.proj p J j ≫ Functor.whiskerRight p uliftFunctor.{w'} := by
  ext A e; exact congr_arg ULift.up (e.property i j)

/-- Universal morphism `F ⟶ fiberPower p J` induced by a compatible family of natural
transformations `f : J → (F ⟶ E ⋙ uliftFunctor)`. -/
noncomputable def fiberPower.lift (p : E ⟶ Y) (J : Type w') {F : C ⥤ Type (max w w')}
    (f : J → (F ⟶ E ⋙ uliftFunctor.{w'}))
    (hf : ∀ i j : J, f i ≫ Functor.whiskerRight p uliftFunctor.{w'} =
      f j ≫ Functor.whiskerRight p uliftFunctor.{w'}) :
    F ⟶ fiberPower p J where
  app A := TypeCat.ofHom fun x ↦
    ⟨fun j ↦ ((f j).app A x).down, fun i j ↦
      congr_arg (fun γ : F ⟶ Y ⋙ uliftFunctor.{w'} ↦ (γ.app A x).down) (hf i j)⟩
  naturality _ _ g := by
    ext x j
    exact congr_arg ULift.down (NatTrans.naturality_apply (f j) g x)

@[simp] theorem fiberPower.val_lift_app (p : E ⟶ Y) (J : Type w') {F : C ⥤ Type (max w w')}
    (f : J → (F ⟶ E ⋙ uliftFunctor.{w'}))
    (hf : ∀ i j : J, f i ≫ Functor.whiskerRight p uliftFunctor.{w'} =
      f j ≫ Functor.whiskerRight p uliftFunctor.{w'}) (A : C) (x : F.obj A) (j : J) :
    fiberPower.val ((fiberPower.lift p J f hf).app A x) j = ((f j).app A x).down := (rfl)

/-- Postcomposing `fiberPower.lift` with the `j`-th projection recovers `f j`. -/
@[reassoc (attr := simp)] theorem fiberPower.lift_proj (p : E ⟶ Y) (J : Type w')
    {F : C ⥤ Type (max w w')} (f : J → (F ⟶ E ⋙ uliftFunctor.{w'}))
    (hf : ∀ i j : J, f i ≫ Functor.whiskerRight p uliftFunctor.{w'} =
      f j ≫ Functor.whiskerRight p uliftFunctor.{w'}) (j : J) :
    fiberPower.lift p J f hf ≫ fiberPower.proj p J j = f j := (rfl)

/-- Two natural transformations into `fiberPower p J` are equal if they agree after all
projections. -/
@[ext] theorem fiberPower.hom_ext {p : E ⟶ Y} {J : Type w'} {F : C ⥤ Type (max w w')}
    {α β : F ⟶ fiberPower p J}
    (h : ∀ j : J, α ≫ fiberPower.proj p J j = β ≫ fiberPower.proj p J j) :
    α = β := by
  ext A x j
  exact congr_arg (fun γ : F ⟶ E ⋙ uliftFunctor.{w'} ↦ (γ.app A x).down) (h j)

/-- Reindexing a fibre power along `σ : J' → J`. -/
noncomputable def fiberPower.reindex (p : E ⟶ Y) {J J' : Type w'} (σ : J' → J) :
    fiberPower p J ⟶ fiberPower p J' :=
  fiberPower.lift p J' (fun j' ↦ fiberPower.proj p J (σ j'))
    fun i j ↦ fiberPower.condition p J (σ i) (σ j)

@[simp] theorem fiberPower.val_reindex_app (p : E ⟶ Y) {J J' : Type w'} (σ : J' → J) (A : C)
    (e : (fiberPower p J).obj A) (j' : J') :
    fiberPower.val ((fiberPower.reindex p σ).app A e) j' = fiberPower.val e (σ j') := (rfl)

@[simp] theorem fiberPower.reindex_id (p : E ⟶ Y) (J : Type w') :
    fiberPower.reindex p (id : J → J) = 𝟙 (fiberPower p J) := (rfl)

@[simp] theorem fiberPower.reindex_comp (p : E ⟶ Y) {J₁ J₂ J₃ : Type w'}
    (σ : J₂ → J₁) (τ : J₃ → J₂) :
    fiberPower.reindex p (σ ∘ τ) = fiberPower.reindex p σ ≫ fiberPower.reindex p τ := (rfl)

/-- Reindexing along `σ : J' → J` followed by projection `j'` is projection `σ j'`. -/
@[reassoc (attr := simp)] theorem fiberPower.reindex_proj (p : E ⟶ Y) {J J' : Type w'}
    (σ : J' → J) (j' : J') :
    fiberPower.reindex p σ ≫ fiberPower.proj p J' j' = fiberPower.proj p J (σ j') := (rfl)

end TauCeti.CategoryTheory.Limits
