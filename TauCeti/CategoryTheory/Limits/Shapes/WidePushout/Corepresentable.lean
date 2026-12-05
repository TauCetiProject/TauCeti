/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import TauCeti.CategoryTheory.Yoneda

/-!
# Corepresentability of fibre powers via wide pushouts

For a natural transformation `p : E ⟶ Y` between `Type`-valued functors on `C` and an index type
`J`, `TauCeti.CategoryTheory.Limits.fiberPower p J` sends `A : C` to families `e : J → E.obj A`
with a common image under `p.app A` (the `(m + 1)`-fold Čech fibre power for `J = Fin (m + 1)`).
When `J` is nonempty, morphisms out of `widePushout B X f` correspond bijectively to compatible
families of morphisms out of `X j` (`TauCeti.CategoryTheory.Limits.widePushoutHomEquiv`). Thus the
`J`-fold fibre powers of `coyoneda.map φ.op` and `uliftCoyoneda.map φ.op` are corepresented by the
wide pushout of `J` copies of `φ`, compatibly with index reindexing, and
`fiberPowerNatTransEquiv` specializes `CorepresentableBy.natTransEquiv` for `coyoneda.map φ.op`.

## Main definitions

* `TauCeti.CategoryTheory.Limits.fiberPower`, `TauCeti.CategoryTheory.Limits.fiberPower.proj`,
  `TauCeti.CategoryTheory.Limits.fiberPower.reindex`: `J`-fold fibre power, projections, and
  reindexing.
* `TauCeti.CategoryTheory.Limits.widePushoutHomEquiv`,
  `TauCeti.CategoryTheory.Limits.widePushoutReindex`: universal equivalence and index-reindexing
  morphisms for wide pushouts.
* `TauCeti.CategoryTheory.Limits.fiberPowerCorepresentableBy`,
  `TauCeti.CategoryTheory.Limits.fiberPowerUliftCorepresentableBy`,
  `TauCeti.CategoryTheory.Limits.fiberPowerNatTransEquiv`: corepresentations and Yoneda
  equivalence.

## Main results

* `TauCeti.CategoryTheory.Limits.fiberPower.condition`,
  `TauCeti.CategoryTheory.Limits.fiberPower.reindex_proj`: compatibility of projections and
  reindexing.
* `TauCeti.CategoryTheory.Limits.ι_widePushoutHomEquiv_symm`,
  `TauCeti.CategoryTheory.Limits.head_widePushoutHomEquiv_symm`: action of `widePushoutHomEquiv`
  and its inverse on legs and head.
* `TauCeti.CategoryTheory.Limits.ι_widePushoutReindex`,
  `TauCeti.CategoryTheory.Limits.head_widePushoutReindex`,
  `TauCeti.CategoryTheory.Limits.fiberPowerCorepresentableBy_homEquiv_widePushoutReindex_comp`,
  `TauCeti.CategoryTheory.Limits.fiberPowerUliftCorepresentableBy_homEquiv_widePushoutReindex_comp`:
  functoriality of wide-pushout reindexing and compatibility with corepresentations.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.cech`, `New.Variety.cech.proj`) and
  `src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`New.Variety.exists_repr_cech`).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w' w'' w'''

namespace TauCeti.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section FiberPower

variable {E Y : C ⥤ Type w} (p : E ⟶ Y) (J : Type w')

/-- The `J`-fold fibre power of `p : E ⟶ Y`, sending `A : C` to families `e : J → E.obj A` whose
entries have a common image under `p.app A`. -/
@[expose] def fiberPower : C ⥤ Type (max w w') where
  obj A := { e : J → E.obj A // ∀ i j : J, p.app A (e i) = p.app A (e j) }
  map {A A'} g := TypeCat.ofHom fun e ↦
    ⟨fun i ↦ E.map g (e.val i), fun i j ↦ by
      simp [NatTrans.naturality_apply, e.property i j]⟩
  map_id _ := by ext e i; simp
  map_comp _ _ := by ext e i; simp

@[simp] theorem fiberPower.map_apply_coe {A A' : C} (g : A ⟶ A')
    (e : (fiberPower p J).obj A) (i : J) :
    ((fiberPower p J).map g e).val i = E.map g (e.val i) := rfl

/-- The `j`-th projection `fiberPower p J ⟶ E ⋙ uliftFunctor`. -/
def fiberPower.proj (j : J) : fiberPower p J ⟶ E ⋙ uliftFunctor.{w'} where
  app _ := TypeCat.ofHom fun e ↦ ULift.up (e.val j)
  naturality _ _ _ := rfl

@[simp] theorem fiberPower.proj_app_down (j : J) (A : C) (e : (fiberPower p J).obj A) :
    ((fiberPower.proj p J j).app A e).down = e.val j := (rfl)

/-- All projections from `fiberPower p J` agree after composing with `p`. -/
@[reassoc] theorem fiberPower.condition (i j : J) :
    fiberPower.proj p J i ≫ Functor.whiskerRight p uliftFunctor.{w'} =
      fiberPower.proj p J j ≫ Functor.whiskerRight p uliftFunctor.{w'} := by
  ext A e; exact congr_arg ULift.up (e.property i j)

/-- Reindexing a fibre power along `σ : J' → J`. -/
def fiberPower.reindex {J J' : Type w'} (σ : J' → J) :
    fiberPower p J ⟶ fiberPower p J' where
  app _ := TypeCat.ofHom fun e ↦ ⟨fun j' ↦ e.val (σ j'), fun i j ↦ e.property (σ i) (σ j)⟩
  naturality _ _ _ := rfl

@[simp] theorem fiberPower.reindex_app_coe {J J' : Type w'} (σ : J' → J) (A : C)
    (e : (fiberPower p J).obj A) (j' : J') :
    ((fiberPower.reindex p σ).app A e).val j' = e.val (σ j') := (rfl)

@[simp] theorem fiberPower.reindex_id :
    fiberPower.reindex p (id : J → J) = 𝟙 (fiberPower p J) := (rfl)

@[simp] theorem fiberPower.reindex_comp {J₁ J₂ J₃ : Type w'} (σ : J₂ → J₁) (τ : J₃ → J₂) :
    fiberPower.reindex p (σ ∘ τ) = fiberPower.reindex p σ ≫ fiberPower.reindex p τ := (rfl)

/-- Reindexing along `σ : J' → J` followed by projection `j'` is projection `σ j'`. -/
@[reassoc (attr := simp)] theorem fiberPower.reindex_proj {J J' : Type w'} (σ : J' → J) (j' : J') :
    fiberPower.reindex p σ ≫ fiberPower.proj p J' j' = fiberPower.proj p J (σ j') := (rfl)

end FiberPower

section WidePushoutCorepresentable

/-- For nonempty `J`, morphisms `widePushout B X f ⟶ A` correspond bijectively to families
`e : ∀ j : J, X j ⟶ A` with `f i ≫ e i = f j ≫ e j` for all `i, j`. -/
noncomputable def widePushoutHomEquiv {B : C} {J : Type w} [Nonempty J] {X : J → C}
    (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] (A : C) :
    (widePushout B X f ⟶ A) ≃ { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j } where
  toFun g := ⟨fun j ↦ WidePushout.ι f j ≫ g, fun i j ↦ by
    dsimp only; rw [WidePushout.arrow_ι_assoc, WidePushout.arrow_ι_assoc]⟩
  invFun e := WidePushout.desc (f (Classical.arbitrary J) ≫ e.val (Classical.arbitrary J)) e.val
    fun j ↦ e.property j (Classical.arbitrary J)
  left_inv g := by
    refine WidePushout.hom_ext _ _ _ (fun j ↦ WidePushout.ι_desc ..) ?_
    rw [WidePushout.head_desc, WidePushout.arrow_ι_assoc]
  right_inv e := Subtype.ext (funext fun j ↦ WidePushout.ι_desc ..)

@[simp] theorem widePushoutHomEquiv_apply_coe {B : C} {J : Type w} [Nonempty J] {X : J → C}
    (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C} (g : widePushout B X f ⟶ A) (j : J) :
    (widePushoutHomEquiv f A g).val j = WidePushout.ι f j ≫ g := (rfl)

/-- The inverse of `widePushoutHomEquiv` restricts along `WidePushout.ι f j` to `e.val j`. -/
@[reassoc (attr := simp)] theorem ι_widePushoutHomEquiv_symm {B : C} {J : Type w} [Nonempty J]
    {X : J → C} (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C}
    (e : { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j }) (j : J) :
    WidePushout.ι f j ≫ (widePushoutHomEquiv f A).symm e = e.val j := WidePushout.ι_desc ..

/-- The inverse of `widePushoutHomEquiv` restricts along `WidePushout.head f` to `f j ≫ e.val j`
for any `j : J`. -/
@[reassoc (attr := simp)] theorem head_widePushoutHomEquiv_symm {B : C} {J : Type w} [Nonempty J]
    {X : J → C} (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C}
    (e : { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j }) (j : J) :
    WidePushout.head f ≫ (widePushoutHomEquiv f A).symm e = f j ≫ e.val j := by
  rw [← WidePushout.arrow_ι_assoc, ι_widePushoutHomEquiv_symm]

section ConstantCopies

variable {B X : C} (φ : B ⟶ X) (J : Type w) [Nonempty J]
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]

/-- The `J`-fold fibre power of `coyoneda.map φ.op` is corepresented by the wide pushout of `J`
copies of `φ`. -/
noncomputable def fiberPowerCorepresentableBy :
    (fiberPower (coyoneda.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := widePushoutHomEquiv (fun _ : J ↦ φ) A
  homEquiv_comp _ _ := Subtype.ext (funext fun _ ↦ (Category.assoc _ _ _).symm)

@[simp] theorem fiberPowerCorepresentableBy_homEquiv_apply_coe {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    ((fiberPowerCorepresentableBy φ J).homEquiv g).val j =
      WidePushout.ι (fun _ : J ↦ φ) j ≫ g := (rfl)

@[reassoc (attr := simp)] theorem ι_fiberPowerCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (coyoneda.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫ (fiberPowerCorepresentableBy φ J).homEquiv.symm e =
      e.val j :=
  ι_widePushoutHomEquiv_symm ..

/-- The `J`-fold fibre power of `uliftCoyoneda.map φ.op` is corepresented by the wide pushout of
`J` copies of `φ`. -/
noncomputable def fiberPowerUliftCorepresentableBy :
    (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := (widePushoutHomEquiv (fun _ : J ↦ φ) A).trans
    { toFun e := ⟨fun j ↦ ⟨e.val j⟩, fun i j ↦ congr_arg ULift.up (e.property i j)⟩
      invFun e := ⟨fun j ↦ (e.val j).down, fun i j ↦ congr_arg ULift.down (e.property i j)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  homEquiv_comp _ _ := Subtype.ext (funext fun _ ↦ congr_arg ULift.up (Category.assoc _ _ _).symm)

@[simp] theorem fiberPowerUliftCorepresentableBy_homEquiv_apply_coe {A : C}
    (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) (j : J) :
    ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g).val j =
      ULift.up (WidePushout.ι (fun _ : J ↦ φ) j ≫ g) := (rfl)

@[reassoc (attr := simp)] theorem ι_fiberPowerUliftCorepresentableBy_homEquiv_symm {A : C}
    (e : (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).obj A) (j : J) :
    WidePushout.ι (fun _ : J ↦ φ) j ≫
      (fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv.symm e = (e.val j).down :=
  ι_widePushoutHomEquiv_symm ..

/-- Natural transformations `fiberPower (coyoneda.map φ.op) J ⟶ G` correspond bijectively to
sections of `G` at the wide pushout of `J` copies of `φ`. -/
noncomputable def fiberPowerNatTransEquiv (G : C ⥤ Type (max v w)) :
    (fiberPower (coyoneda.map φ.op) J ⟶ G) ≃ G.obj (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) :=
  (fiberPowerCorepresentableBy φ J).natTransEquiv G

end ConstantCopies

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

@[simp] theorem widePushoutReindex_id {J : Type w}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] :
    widePushoutReindex φ (id : J → J) = 𝟙 _ :=
  WidePushout.hom_ext _ _ _ (fun j ↦ by simp) (by simp)

@[simp] theorem widePushoutReindex_comp {J : Type w} {J' : Type w''} {J'' : Type w'''}
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]
    [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    [HasWidePushout B (fun _ : J'' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) (τ : J'' → J') :
    widePushoutReindex φ (σ ∘ τ) = widePushoutReindex φ τ ≫ widePushoutReindex φ σ :=
  WidePushout.hom_ext _ _ _ (fun j'' ↦ by simp) (by simp)

end Reindex

section ReindexCompat

variable {B X : C} (φ : B ⟶ X) {J J' : Type w} [Nonempty J] [Nonempty J']
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]

/-- Under `fiberPowerCorepresentableBy`, precomposition with `widePushoutReindex φ σ` corresponds to
reindexing along `σ`. -/
theorem fiberPowerCorepresentableBy_homEquiv_widePushoutReindex_comp
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerCorepresentableBy φ J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (coyoneda.map φ.op) σ).app A
        ((fiberPowerCorepresentableBy φ J).homEquiv g) :=
  Subtype.ext (funext fun j' ↦ ι_widePushoutReindex_assoc φ σ j' g)

/-- Under `fiberPowerUliftCorepresentableBy`, precomposition with `widePushoutReindex φ σ`
corresponds to reindexing along `σ`. -/
theorem fiberPowerUliftCorepresentableBy_homEquiv_widePushoutReindex_comp
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (uliftCoyoneda.{w'}.map φ.op) σ).app A
        ((fiberPowerUliftCorepresentableBy.{u, v, w, w'} φ J).homEquiv g) :=
  Subtype.ext (funext fun j' ↦ congr_arg ULift.up (ι_widePushoutReindex_assoc φ σ j' g))

end ReindexCompat

end WidePushoutCorepresentable

end TauCeti.CategoryTheory.Limits
