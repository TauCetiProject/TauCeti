/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Universal equivalence and index reindexing for wide pushouts

When `J` is nonempty, morphisms out of `widePushout B X f` correspond bijectively to families of
morphisms `e : ∀ j : J, X j ⟶ A` satisfying `f i ≫ e i = f j ≫ e j` for all `i, j : J`
(`TauCeti.CategoryTheory.Limits.widePushoutHomEquiv`). For wide pushouts of constant copies of a
morphism `φ : B ⟶ X`, any map `σ : J' → J` induces a functorial reindexing morphism
`TauCeti.CategoryTheory.Limits.widePushoutReindex φ σ`.

## Main definitions

* `TauCeti.CategoryTheory.Limits.widePushoutHomEquiv`: equivalence between morphisms out of a
  nonempty-indexed wide pushout and compatible families of leg morphisms.
* `TauCeti.CategoryTheory.Limits.widePushoutReindex`: morphism between wide pushouts of copies of
  `φ : B ⟶ X` induced by an index map `σ : J' → J`.

## Main results

* `TauCeti.CategoryTheory.Limits.wideSpan_map_comp_app`: compatibility of cocone legs over
  `wideSpan B X f`.
* `TauCeti.CategoryTheory.Limits.widePushoutHomEquiv_apply_coe`,
  `TauCeti.CategoryTheory.Limits.ι_widePushoutHomEquiv_symm`,
  `TauCeti.CategoryTheory.Limits.head_widePushoutHomEquiv_symm`: action of `widePushoutHomEquiv`
  and its inverse on legs and head.
* `TauCeti.CategoryTheory.Limits.ι_widePushoutReindex`,
  `TauCeti.CategoryTheory.Limits.head_widePushoutReindex`,
  `TauCeti.CategoryTheory.Limits.widePushoutReindex_id`,
  `TauCeti.CategoryTheory.Limits.widePushoutReindex_comp`: universal characterizations and
  functoriality of `widePushoutReindex`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`New.Variety.exists_repr_cech`).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w'' w'''

namespace TauCeti.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- For a natural transformation `c : WidePushoutShape.wideSpan B X f ⟶ (Functor.const _).obj A`
(the legs of a cocone with apex `A`), composing `f j` with `c.app (some j)` equals `c.app none`. -/
theorem wideSpan_map_comp_app {B A : C} {J : Type w} {X : J → C} (f : ∀ j : J, B ⟶ X j)
    (c : WidePushoutShape.wideSpan B X f ⟶ (Functor.const _).obj A) (j : J) :
    f j ≫ c.app (some j) = c.app none := by
  simpa [WidePushoutShape.wideSpan] using c.naturality (WidePushoutShape.Hom.init j)

/-- For nonempty `J`, morphisms `widePushout B X f ⟶ A` correspond bijectively to families
`e : ∀ j : J, X j ⟶ A` with `f i ≫ e i = f j ≫ e j` for all `i, j`. -/
noncomputable def widePushoutHomEquiv {B : C} {J : Type w} [Nonempty J] {X : J → C}
    (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] (A : C) :
    (widePushout B X f ⟶ A) ≃ { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j } :=
  (colimit.isColimit (WidePushoutShape.wideSpan B X f)).homEquiv.trans
    { toFun c := ⟨fun j ↦ c.app (some j), fun i j ↦
        (wideSpan_map_comp_app f c i).trans (wideSpan_map_comp_app f c j).symm⟩
      invFun e := (WidePushoutShape.mkCocone (F := WidePushoutShape.wideSpan B X f)
        (f (Classical.arbitrary J) ≫ e.val (Classical.arbitrary J)) e.val
        fun j ↦ e.property j (Classical.arbitrary J)).ι
      left_inv c := by
        ext s
        cases s with
        | none => exact wideSpan_map_comp_app f c (Classical.arbitrary J)
        | some j => exact WidePushoutShape.mkCocone_ι_app _ _ _ (some j)
      right_inv _ := Subtype.ext (funext fun j ↦ by simp [WidePushoutShape.mkCocone_ι_app]) }

/-- The inverse of `widePushoutHomEquiv` restricts along `WidePushout.ι f j` to `e.val j`. -/
@[reassoc (attr := simp)] theorem ι_widePushoutHomEquiv_symm {B : C} {J : Type w} [Nonempty J]
    {X : J → C} (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C}
    (e : { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j }) (j : J) :
    WidePushout.ι f j ≫ (widePushoutHomEquiv f A).symm e = e.val j := by
  simp only [widePushoutHomEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk,
    WidePushout.ι, ← colimit.cocone_ι]
  rw [(colimit.isColimit (WidePushoutShape.wideSpan B X f)).ι_app_homEquiv_symm]
  simp [WidePushoutShape.mkCocone_ι_app]

/-- The `j`-th leg of `widePushoutHomEquiv f A g` is `WidePushout.ι f j ≫ g`. -/
@[simp] theorem widePushoutHomEquiv_apply_coe {B : C} {J : Type w} [Nonempty J] {X : J → C}
    (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C} (g : widePushout B X f ⟶ A) (j : J) :
    (widePushoutHomEquiv f A g).val j = WidePushout.ι f j ≫ g := by
  rw [← ι_widePushoutHomEquiv_symm f (widePushoutHomEquiv f A g) j, Equiv.symm_apply_apply]

/-- The inverse of `widePushoutHomEquiv` restricts along `WidePushout.head f` to `f j ≫ e.val j`
for any `j : J`. -/
@[reassoc] theorem head_widePushoutHomEquiv_symm {B : C} {J : Type w} [Nonempty J]
    {X : J → C} (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C}
    (e : { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j }) (j : J) :
    WidePushout.head f ≫ (widePushoutHomEquiv f A).symm e = f j ≫ e.val j := by
  rw [← WidePushout.arrow_ι_assoc, ι_widePushoutHomEquiv_symm]

section Reindex

variable {B X : C} (φ : B ⟶ X)

/-- The morphism between wide pushouts of copies of `φ : B ⟶ X` induced by `σ : J' → J`. -/
noncomputable def widePushoutReindex {J : Type w} {J' : Type w''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) :
    widePushout B (fun _ : J' ↦ X) (fun _ ↦ φ) ⟶ widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) :=
  WidePushout.desc (WidePushout.head (fun _ : J ↦ φ))
    (fun j' ↦ WidePushout.ι (fun _ : J ↦ φ) (σ j'))
    fun j' ↦ WidePushout.arrow_ι (fun _ : J ↦ φ) (σ j')

/-- `widePushoutReindex φ σ` sends the `j'`-th inclusion to the `(σ j')`-th inclusion. -/
@[reassoc (attr := simp)] theorem ι_widePushoutReindex {J : Type w} {J' : Type w''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) (j' : J') :
    WidePushout.ι (fun _ : J' ↦ φ) j' ≫ widePushoutReindex φ σ =
      WidePushout.ι (fun _ : J ↦ φ) (σ j') := WidePushout.ι_desc ..

/-- `widePushoutReindex φ σ` commutes with the head morphism. -/
@[reassoc (attr := simp)] theorem head_widePushoutReindex {J : Type w} {J' : Type w''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) :
    WidePushout.head (fun _ : J' ↦ φ) ≫ widePushoutReindex φ σ =
      WidePushout.head (fun _ : J ↦ φ) := WidePushout.head_desc ..

/-- Reindexing a wide pushout along the identity index map is the identity morphism. -/
@[simp] theorem widePushoutReindex_id {J : Type w}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] :
    widePushoutReindex φ (id : J → J) = 𝟙 _ :=
  WidePushout.hom_ext _ _ _ (fun j ↦ by simp) (by simp)

/-- Reindexing a wide pushout is covariant in the index map:
`widePushoutReindex φ (σ ∘ τ) = widePushoutReindex φ τ ≫ widePushoutReindex φ σ`. -/
@[simp] theorem widePushoutReindex_comp {J : Type w} {J' : Type w''} {J'' : Type w'''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]
    [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    [HasWidePushout B (fun _ : J'' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) (τ : J'' → J') :
    widePushoutReindex φ (σ ∘ τ) = widePushoutReindex φ τ ≫ widePushoutReindex φ σ :=
  WidePushout.hom_ext _ _ _ (fun j'' ↦ by simp) (by simp)

end Reindex

end TauCeti.CategoryTheory.Limits
