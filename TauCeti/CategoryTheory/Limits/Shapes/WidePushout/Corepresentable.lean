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
`J`, `CategoryTheory.Limits.fiberPower p J` sends `A : C` to families `e : J → E.obj A` with a
common image under `p.app A` (the `(m + 1)`-fold Čech fibre power for `J = Fin (m + 1)`). When `J`
is nonempty, morphisms out of `widePushout B X f` correspond bijectively to compatible families of
morphisms out of `X j` (`CategoryTheory.Limits.widePushoutHomEquiv`). Thus the `J`-fold fibre power
of `coyoneda.map φ.op` (and `uliftCoyoneda.map φ.op`) is corepresented by the wide pushout of `J`
copies of `φ`, compatibly with reindexing and `CorepresentableBy.natTransEquiv`.

## Main definitions

* `CategoryTheory.Limits.fiberPower`, `CategoryTheory.Limits.fiberPower.proj`,
  `CategoryTheory.Limits.fiberPower.reindex`: `J`-fold fibre power, projections, and reindexing.
* `CategoryTheory.Limits.widePushoutHomEquiv`, `CategoryTheory.Limits.widePushoutReindex`:
  universal equivalence and index-reindexing morphisms for wide pushouts.
* `CategoryTheory.Limits.fiberPowerCorepresentableBy`,
  `CategoryTheory.Limits.fiberPowerUliftCorepresentableBy`,
  `CategoryTheory.Limits.fiberPowerNatTransEquiv`: corepresentations and Yoneda equivalence.

## Main results

* `CategoryTheory.Limits.fiberPower.proj_comp`, `CategoryTheory.Limits.fiberPower.reindex_proj`,
  `CategoryTheory.Limits.widePushoutHomEquiv_symm_ι`, `CategoryTheory.Limits.ι_widePushoutReindex`,
  `CategoryTheory.Limits.fiberPowerCorepresentableBy_reindex`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.cech`, `New.Variety.cech.proj`) and
  `src/Lib/PadicComparison/Descent/AlmostDescent.lean` (`New.Variety.exists_repr_cech`).
-/

public section

open CategoryTheory

universe u v w w' w''

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section FiberPower

variable {E Y : C ⥤ Type w} (p : E ⟶ Y) (J : Type w')

/-- The `J`-fold fibre power of `p : E ⟶ Y`, sending `A : C` to families `e : J → E.obj A` whose
entries have a common image under `p.app A`. -/
@[expose] def fiberPower : C ⥤ Type (max w w') where
  obj A := { e : J → E.obj A // ∀ i j : J, p.app A (e i) = p.app A (e j) }
  map {A A'} g := TypeCat.ofHom fun e ↦
    ⟨fun i ↦ E.map g (e.val i), fun i j ↦ by
      have hi := ConcreteCategory.congr_hom (p.naturality g) (e.val i)
      have hj := ConcreteCategory.congr_hom (p.naturality g) (e.val j)
      simpa using hi.trans ((congr_arg (Y.map g) (e.property i j)).trans hj.symm)⟩
  map_id _ := by ext e i; simp
  map_comp _ _ := by ext e i; simp

/-- The `j`-th projection `fiberPower p J ⟶ E ⋙ uliftFunctor`. -/
@[expose] def fiberPower.proj (j : J) : fiberPower p J ⟶ E ⋙ uliftFunctor.{w'} where
  app _ := TypeCat.ofHom fun e ↦ ULift.up (e.val j)
  naturality _ _ _ := rfl

/-- All projections from `fiberPower p J` agree after composing with `p`. -/
@[reassoc] theorem fiberPower.proj_comp (i j : J) :
    fiberPower.proj p J i ≫ Functor.whiskerRight p uliftFunctor.{w'} =
      fiberPower.proj p J j ≫ Functor.whiskerRight p uliftFunctor.{w'} := by
  ext A e; exact congr_arg ULift.up (e.property i j)

/-- Reindexing a fibre power along `σ : J' → J`. -/
@[expose] def fiberPower.reindex {J J' : Type w'} (σ : J' → J) :
    fiberPower p J ⟶ fiberPower p J' where
  app _ := TypeCat.ofHom fun e ↦ ⟨fun j' ↦ e.val (σ j'), fun i j ↦ e.property (σ i) (σ j)⟩
  naturality _ _ _ := rfl

/-- Reindexing along `σ : J' → J` followed by projection `j'` is projection `σ j'`. -/
@[reassoc (attr := simp)] theorem fiberPower.reindex_proj {J J' : Type w'} (σ : J' → J) (j' : J') :
    fiberPower.reindex p σ ≫ fiberPower.proj p J' j' = fiberPower.proj p J (σ j') := rfl

end FiberPower

section WidePushoutCorepresentable

/-- For nonempty `J`, morphisms `widePushout B X f ⟶ A` correspond bijectively to families
`e : ∀ j : J, X j ⟶ A` with `f i ≫ e i = f j ≫ e j` for all `i, j`. -/
@[expose] noncomputable def widePushoutHomEquiv {B : C} {J : Type w} [Nonempty J] {X : J → C}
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

@[simp] theorem widePushoutHomEquiv_symm_ι {B : C} {J : Type w} [Nonempty J] {X : J → C}
    (f : ∀ j : J, B ⟶ X j) [HasWidePushout B X f] {A : C}
    (e : { e : ∀ j : J, X j ⟶ A // ∀ i j : J, f i ≫ e i = f j ≫ e j }) (j : J) :
    WidePushout.ι f j ≫ (widePushoutHomEquiv f A).symm e = e.val j := WidePushout.ι_desc ..

section ConstantCopies

variable {B X : C} (φ : B ⟶ X) (J : Type w) [Nonempty J]
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)]

/-- The `J`-fold fibre power of `coyoneda.map φ.op` is corepresented by the wide pushout of `J`
copies of `φ`. -/
@[expose] noncomputable def fiberPowerCorepresentableBy :
    (fiberPower (coyoneda.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := widePushoutHomEquiv (fun _ : J ↦ φ) A
  homEquiv_comp _ _ := Subtype.ext (funext fun _ ↦ (Category.assoc _ _ _).symm)

/-- The `J`-fold fibre power of `uliftCoyoneda.map φ.op` is corepresented by the wide pushout of
`J` copies of `φ`. -/
@[expose] noncomputable def fiberPowerUliftCorepresentableBy :
    (fiberPower (uliftCoyoneda.{w'}.map φ.op) J).CorepresentableBy
      (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) where
  homEquiv {A} := (widePushoutHomEquiv (fun _ : J ↦ φ) A).trans
    { toFun e := ⟨fun j ↦ ⟨e.val j⟩, fun i j ↦ congr_arg ULift.up (e.property i j)⟩
      invFun e := ⟨fun j ↦ (e.val j).down, fun i j ↦ congr_arg ULift.down (e.property i j)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  homEquiv_comp _ _ := Subtype.ext (funext fun _ ↦ congr_arg ULift.up (Category.assoc _ _ _).symm)

/-- Natural transformations `fiberPower (coyoneda.map φ.op) J ⟶ G` correspond bijectively to
sections of `G` at the wide pushout of `J` copies of `φ`. -/
noncomputable def fiberPowerNatTransEquiv (G : C ⥤ Type (max v w)) :
    (fiberPower (coyoneda.map φ.op) J ⟶ G) ≃ G.obj (widePushout B (fun _ : J ↦ X) (fun _ ↦ φ)) :=
  (fiberPowerCorepresentableBy φ J).natTransEquiv G

end ConstantCopies

section Reindex

variable {B X : C} (φ : B ⟶ X) {J : Type w} {J' : Type w''}
  [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]

/-- The morphism between wide pushouts of copies of `φ : B ⟶ X` induced by `σ : J' → J`. -/
noncomputable def widePushoutReindex (σ : J' → J) :
    widePushout B (fun _ : J' ↦ X) (fun _ ↦ φ) ⟶ widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) :=
  WidePushout.desc (WidePushout.head (fun _ : J ↦ φ))
    (fun j' ↦ WidePushout.ι (fun _ : J ↦ φ) (σ j'))
    fun j' ↦ WidePushout.arrow_ι (fun _ : J ↦ φ) (σ j')

@[reassoc (attr := simp)] theorem ι_widePushoutReindex (σ : J' → J) (j' : J') :
    WidePushout.ι (fun _ : J' ↦ φ) j' ≫ widePushoutReindex φ σ =
      WidePushout.ι (fun _ : J ↦ φ) (σ j') := WidePushout.ι_desc ..

/-- Under `fiberPowerCorepresentableBy`, precomposition with `widePushoutReindex φ σ` corresponds to
reindexing along `σ`. -/
theorem fiberPowerCorepresentableBy_reindex {J J' : Type w} [Nonempty J] [Nonempty J']
    [HasWidePushout B (fun _ : J ↦ X) (fun _ ↦ φ)] [HasWidePushout B (fun _ : J' ↦ X) (fun _ ↦ φ)]
    (σ : J' → J) {A : C} (g : widePushout B (fun _ : J ↦ X) (fun _ ↦ φ) ⟶ A) :
    (fiberPowerCorepresentableBy φ J').homEquiv (widePushoutReindex φ σ ≫ g) =
      (fiberPower.reindex (coyoneda.map φ.op) σ).app A
        ((fiberPowerCorepresentableBy φ J).homEquiv g) :=
  Subtype.ext (funext fun j' ↦ ι_widePushoutReindex_assoc φ σ j' g)

end Reindex

end WidePushoutCorepresentable

end CategoryTheory.Limits
