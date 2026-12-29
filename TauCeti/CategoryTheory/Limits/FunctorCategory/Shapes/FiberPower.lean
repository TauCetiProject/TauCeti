/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Yoneda

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Types.Multiequalizer
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.Types.Basic

/-!
# Fibre powers of natural transformations between Type-valued functors

For a natural transformation `p : E ⟶ Y` between `Type`-valued functors on `C` and an index type
`J`, we realize the `J`-fold fibre power `TauCeti.CategoryTheory.Limits.fiberPower p J` as the
Mathlib multiequalizer of `TauCeti.CategoryTheory.Limits.fiberPowerIndex p J` over
`MulticospanShape.prod J`, with constant left object `E ⋙ uliftFunctor`, constant right object
`Y ⋙ uliftFunctor`, and both arrow families given by `Functor.whiskerRight p uliftFunctor`.

Projections (`Multiequalizer.ι`), compatibility (`Multiequalizer.condition`), lifts
(`Multiequalizer.lift`), and extensionality (`Multiequalizer.hom_ext`) are therefore supplied
directly by Mathlib's `Multiequalizer` API. We add functorial index reindexing
(`TauCeti.CategoryTheory.Limits.fiberPower.reindex`) and the concrete evaluation equivalence
(`TauCeti.CategoryTheory.Limits.fiberPowerObjEquiv`) for Čech-type fibre powers `E ×_Y ⋯ ×_Y E`.

For an index type in `Type` the lifts to a larger universe can be dropped: `fiberPower.proj p j` is
the projection to `E` itself, and points of the fibre power and maps to it are determined by these
projections (`fiberPower.obj_ext_proj`, `fiberPower.hom_ext_proj`), with `fiberPower.lift` the map
with given projections. Fibre powers are iterated fibre products
(`isPullback_fiberPower_reindex_castSucc`), so a property of maps stable under base change and
composition passes from `p` to the maps from its fibre powers to `Y`
(`CategoryTheory.MorphismProperty.whiskerLeft_fiberPower_proj_comp`). As a functor of the map `p`,
the fibre power of a map of sets is corepresentable
(`isCorepresentable_fiberPower_leftToRight`), and so commutes with limits.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.cech`, `New.Variety.cech.proj`).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace TauCeti.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {E Y : C ⥤ Type w}

/-- The multicospan index over `MulticospanShape.prod J` whose multiequalizer is the `J`-fold
fibre power of `p : E ⟶ Y` in `C ⥤ Type (max w w')`. -/
@[expose, simps]
def fiberPowerIndex (p : E ⟶ Y) (J : Type w') :
    MulticospanIndex (MulticospanShape.prod J) (C ⥤ Type (max w w')) where
  left _ := E ⋙ uliftFunctor.{w'}
  right _ := Y ⋙ uliftFunctor.{w'}
  fst _ := Functor.whiskerRight p uliftFunctor.{w'}
  snd _ := Functor.whiskerRight p uliftFunctor.{w'}

/-- The `J`-fold fibre power of `p : E ⟶ Y`, defined as the multiequalizer of
`fiberPowerIndex p J`. -/
noncomputable abbrev fiberPower (p : E ⟶ Y) (J : Type w') : C ⥤ Type (max w w') :=
  multiequalizer (fiberPowerIndex p J)

/-- The evaluated multifork of `fiberPower p J` at `A : C` is a limit multifork. -/
noncomputable def fiberPowerEvalIsLimit (p : E ⟶ Y) (J : Type w') (A : C) :
    IsLimit (Multifork.map (Multiequalizer.multifork (fiberPowerIndex p J))
      ((evaluation C (Type (max w w'))).obj A)) :=
  Multifork.isLimitMapOfPreserves (Multiequalizer.multifork (fiberPowerIndex p J))
    ((evaluation C (Type (max w w'))).obj A) (limit.isLimit (fiberPowerIndex p J).multicospan)

/-- Evaluation of `(fiberPower p J).obj A` identifies sections with families `e : J → E.obj A`
whose entries have a common image under `p.app A`. -/
noncomputable def fiberPowerObjEquiv (p : E ⟶ Y) (J : Type w') (A : C) :
    (fiberPower p J).obj A ≃ { e : J → E.obj A // ∀ i j : J, p.app A (e i) = p.app A (e j) } :=
  (Multifork.IsLimit.sectionsEquiv (fiberPowerEvalIsLimit p J A)).symm.trans
    { toFun s := ⟨fun j ↦ (s.val j).down, fun i j ↦ congr_arg ULift.down (s.property (i, j))⟩
      invFun e := ⟨fun j ↦ ULift.up (e.val j), fun r ↦ congr_arg ULift.up (e.property r.fst r.snd)⟩
      left_inv s := by cases s; congr -- `ULift.up (x.down) = x` by eta for `ULift`
      right_inv _ := Subtype.ext rfl }

/-- The `j`-th coordinate of `fiberPowerObjEquiv p J A e` is the `j`-th multiequalizer projection
evaluated at `e`, unlifted. -/
@[simp] theorem fiberPowerObjEquiv_apply_val (p : E ⟶ Y) (J : Type w') (A : C)
    (e : (fiberPower p J).obj A) (j : J) :
    (fiberPowerObjEquiv p J A e).val j =
      ((Multiequalizer.ι (fiberPowerIndex p J) j).app A e).down :=
  congr_arg ULift.down (Multifork.IsLimit.sectionsEquiv_symm_apply_val
    (fiberPowerEvalIsLimit p J A) e j)

/-- Two elements of `(fiberPower p J).obj A` are equal if all of their multiequalizer projections
agree. -/
@[ext] theorem fiberPower.obj_ext {p : E ⟶ Y} {J : Type w'} {A : C} {x y : (fiberPower p J).obj A}
    (h : ∀ j : J, (Multiequalizer.ι (fiberPowerIndex p J) j).app A x =
      (Multiequalizer.ι (fiberPowerIndex p J) j).app A y) : x = y :=
  (fiberPowerObjEquiv p J A).injective <| Subtype.ext <| funext fun j ↦ by
    simp only [fiberPowerObjEquiv_apply_val, h j]

/-- Evaluating the `j`-th multiequalizer projection on `(fiberPowerObjEquiv p J A).symm e` recovers
`ULift.up (e.val j)`. -/
@[simp] theorem multiequalizer_ι_fiberPowerObjEquiv_symm (p : E ⟶ Y) (J : Type w') (A : C)
    (e : { e : J → E.obj A // ∀ i j : J, p.app A (e i) = p.app A (e j) }) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex p J) j).app A ((fiberPowerObjEquiv p J A).symm e) =
      ULift.up (e.val j) := by
  have h := congr_arg (fun s ↦ s.val j) ((fiberPowerObjEquiv p J A).apply_symm_apply e)
  rw [fiberPowerObjEquiv_apply_val] at h
  exact ULift.ext h

/-- Naturality of `fiberPowerObjEquiv` under morphisms `g : A ⟶ A'` in `C`. -/
theorem fiberPowerObjEquiv_map_val (p : E ⟶ Y) (J : Type w') {A A' : C} (g : A ⟶ A')
    (e : (fiberPower p J).obj A) (j : J) :
    (fiberPowerObjEquiv p J A' ((fiberPower p J).map g e)).val j =
      E.map g ((fiberPowerObjEquiv p J A e).val j) := by
  rw [fiberPowerObjEquiv_apply_val, fiberPowerObjEquiv_apply_val]
  exact congr_arg ULift.down (NatTrans.naturality_apply (Multiequalizer.ι (fiberPowerIndex p J) j)
    g e)

/-- Reindexing a fibre power along `σ : J' → J`, whose `j'`-th projection is the `(σ j')`-th
projection. -/
noncomputable def fiberPower.reindex (p : E ⟶ Y) {J J' : Type w'} (σ : J' → J) :
    fiberPower p J ⟶ fiberPower p J' :=
  Multiequalizer.lift (fiberPowerIndex p J') (fiberPower p J)
    (fun j' ↦ Multiequalizer.ι (fiberPowerIndex p J) (σ j'))
    fun r ↦ Multiequalizer.condition (fiberPowerIndex p J) (σ r.fst, σ r.snd)

/-- Reindexing along `σ : J' → J` followed by projection `j'` is projection `σ j'`. -/
@[reassoc (attr := simp)] theorem fiberPower.reindex_ι (p : E ⟶ Y) {J J' : Type w'}
    (σ : J' → J) (j' : J') :
    fiberPower.reindex p σ ≫ Multiequalizer.ι (fiberPowerIndex p J') j' =
      Multiequalizer.ι (fiberPowerIndex p J) (σ j') :=
  Multiequalizer.lift_ι ..

/-- Pointwise action of `fiberPower.reindex` under the `j'`-th multiequalizer projection. -/
@[simp] theorem fiberPower.reindex_app_ι (p : E ⟶ Y) {J J' : Type w'} (σ : J' → J) (A : C)
    (e : (fiberPower p J).obj A) (j' : J') :
    (Multiequalizer.ι (fiberPowerIndex p J') j').app A ((fiberPower.reindex p σ).app A e) =
      (Multiequalizer.ι (fiberPowerIndex p J) (σ j')).app A e :=
  ConcreteCategory.congr_hom (congr_app (fiberPower.reindex_ι p σ j') A) e

/-- Pointwise action of `fiberPower.reindex` under `fiberPowerObjEquiv`. -/
theorem fiberPowerObjEquiv_reindex_app_val (p : E ⟶ Y) {J J' : Type w'} (σ : J' → J)
    (A : C) (e : (fiberPower p J).obj A) (j' : J') :
    (fiberPowerObjEquiv p J' A ((fiberPower.reindex p σ).app A e)).val j' =
      (fiberPowerObjEquiv p J A e).val (σ j') := by
  simp [fiberPowerObjEquiv_apply_val]

/-- Reindexing a fibre power along the identity index map is the identity morphism. -/
@[simp] theorem fiberPower.reindex_id (p : E ⟶ Y) (J : Type w') :
    fiberPower.reindex p (id : J → J) = 𝟙 (fiberPower p J) :=
  Multiequalizer.hom_ext (fiberPowerIndex p J) _ _ fun (j : J) ↦ by simp

/-- Reindexing a fibre power is contravariant in the index map:
`fiberPower.reindex p (σ ∘ τ) = fiberPower.reindex p σ ≫ fiberPower.reindex p τ`. -/
@[simp] theorem fiberPower.reindex_comp (p : E ⟶ Y) {J₁ J₂ J₃ : Type w'}
    (σ : J₂ → J₁) (τ : J₃ → J₂) :
    fiberPower.reindex p (σ ∘ τ) = fiberPower.reindex p σ ≫ fiberPower.reindex p τ :=
  Multiequalizer.hom_ext (fiberPowerIndex p J₃) _ _ fun (j : J₃) ↦ by
    simp only [reindex_ι, Function.comp_apply, Category.assoc]
    exact (fiberPower.reindex_ι p σ (τ j)).symm

section Projections

variable {B : Type u} [Category.{v} B] {E Y : B ⥤ Type w}

/-- The `j`-th projection `E ×_Y ⋯ ×_Y E ⟶ E` of a fibre power indexed by `J : Type`: the
`Multiequalizer.ι` of `fiberPowerIndex p J`, without the lift of `E` along `uliftFunctor`. -/
noncomputable def fiberPower.proj (p : E ⟶ Y) {J : Type} (j : J) : fiberPower p J ⟶ E where
  app A := ↾fun x ↦ (fiberPowerObjEquiv p J A x).val j
  naturality _ _ g := by
    ext x
    simpa only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply] using
      fiberPowerObjEquiv_map_val p J g x j

/-- The `j`-th projection takes the `j`-th entry of a family of points. -/
@[simp]
theorem fiberPower.proj_app_apply (p : E ⟶ Y) {J : Type} (j : J) (A : B)
    (x : (fiberPower p J).obj A) :
    (fiberPower.proj p j).app A x = (fiberPowerObjEquiv p J A x).val j :=
  (rfl)

/-- Two points of a fibre power are equal if all their projections agree. -/
theorem fiberPower.obj_ext_proj {p : E ⟶ Y} {J : Type} {A : B} {x y : (fiberPower p J).obj A}
    (h : ∀ j : J, (fiberPower.proj p j).app A x = (fiberPower.proj p j).app A y) : x = y :=
  (fiberPowerObjEquiv p J A).injective <| Subtype.ext <| funext fun j ↦ by
    simpa only [fiberPower.proj_app_apply] using h j

/-- Two maps to a fibre power are equal if their composites with all projections agree. -/
theorem fiberPower.hom_ext_proj {p : E ⟶ Y} {J : Type} {Z : B ⥤ Type w} {f g : Z ⟶ fiberPower p J}
    (h : ∀ j : J, f ≫ fiberPower.proj p j = g ≫ fiberPower.proj p j) : f = g := by
  refine NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine fiberPower.obj_ext_proj fun j ↦ ?_
  simpa only [NatTrans.comp_app, types_comp_apply] using
    ConcreteCategory.congr_hom (congr_app (h j) A) x

/-- The entries of a point of a fibre power of `p` have the same image under `p`. -/
@[reassoc]
theorem fiberPower.condition (p : E ⟶ Y) {J : Type} (i j : J) :
    fiberPower.proj p i ≫ p = fiberPower.proj p j ≫ p := by
  ext A x
  simpa only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply,
    fiberPower.proj_app_apply] using (fiberPowerObjEquiv p J A x).property i j

/-- The map to a fibre power of `p` given by a family of maps with the same composite with `p`: the
`Multiequalizer.lift` of the family, without the lift of `E` along `uliftFunctor`. -/
noncomputable def fiberPower.lift {p : E ⟶ Y} {J : Type} {Z : B ⥤ Type w} (f : J → (Z ⟶ E))
    (h : ∀ i j, f i ≫ p = f j ≫ p) : Z ⟶ fiberPower p J :=
  Multiequalizer.lift (fiberPowerIndex p J) Z
    (fun j ↦ f j ≫ { app A := ↾ULift.up })
    fun r ↦ by
      refine NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun (z : Z.obj A) ↦ ?_)
      have hz : p.app A ((f r.fst).app A z) = p.app A ((f r.snd).app A z) := by
        simpa only [NatTrans.comp_app, types_comp_apply] using
          ConcreteCategory.congr_hom (congr_app (h r.fst r.snd) A) z
      -- by definition of `fiberPowerIndex` and `uliftFunctor`, the two composites send `z` to
      -- `ULift.up (p.app A ((f _).app A z))`
      exact congrArg ULift.up hz

/-- The `j`-th multiequalizer projection of `fiberPower.lift f h` is `f j`, followed by the lift of
`E` along `uliftFunctor`. -/
@[reassoc (attr := simp)]
theorem fiberPower.lift_ι {p : E ⟶ Y} {J : Type} {Z : B ⥤ Type w} (f : J → (Z ⟶ E))
    (h : ∀ i j, f i ≫ p = f j ≫ p) (j : J) :
    fiberPower.lift f h ≫ Multiequalizer.ι (fiberPowerIndex p J) j =
      f j ≫ { app A := ↾ULift.up } :=
  Multiequalizer.lift_ι ..

/-- Pointwise action of `fiberPower.lift` under the `j`-th multiequalizer projection. -/
@[simp]
theorem fiberPower.lift_app_ι {p : E ⟶ Y} {J : Type} {Z : B ⥤ Type w} (f : J → (Z ⟶ E))
    (h : ∀ i j, f i ≫ p = f j ≫ p) (A : B) (z : Z.obj A) (j : J) :
    (Multiequalizer.ι (fiberPowerIndex p J) j).app A ((fiberPower.lift f h).app A z) =
      ULift.up ((f j).app A z) :=
  -- composites of maps of functors are evaluated pointwise by definition
  ConcreteCategory.congr_hom (congr_app (fiberPower.lift_ι f h j) A) z

/-- Pointwise action of `fiberPower.lift` under `fiberPowerObjEquiv`. -/
theorem fiberPowerObjEquiv_lift_app_val {p : E ⟶ Y} {J : Type} {Z : B ⥤ Type w} (f : J → (Z ⟶ E))
    (h : ∀ i j, f i ≫ p = f j ≫ p) (A : B) (z : Z.obj A) (j : J) :
    (fiberPowerObjEquiv p J A ((fiberPower.lift f h).app A z)).val j = (f j).app A z := by
  rw [fiberPowerObjEquiv_apply_val, fiberPower.lift_app_ι]

/-- The `j`-th projection of `fiberPower.lift f h` is `f j`. -/
@[reassoc (attr := simp)]
theorem fiberPower.lift_proj {p : E ⟶ Y} {J : Type} {Z : B ⥤ Type w} (f : J → (Z ⟶ E))
    (h : ∀ i j, f i ≫ p = f j ≫ p) (j : J) :
    fiberPower.lift f h ≫ fiberPower.proj p j = f j := by
  ext A z
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply,
    fiberPower.proj_app_apply, fiberPowerObjEquiv_lift_app_val]

/-- Reindexing along `σ` followed by the `j`-th projection is the `σ j`-th projection. -/
@[reassoc (attr := simp)]
theorem fiberPower.reindex_proj (p : E ⟶ Y) {J J' : Type} (σ : J' → J) (j : J') :
    fiberPower.reindex p σ ≫ fiberPower.proj p j = fiberPower.proj p (σ j) := by
  ext A x
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, types_comp_apply,
    fiberPower.proj_app_apply, fiberPowerObjEquiv_reindex_app_val]

/-- The `(k + 2)`-fold fibre power is the fibre product over `Y` of the `(k + 1)`-fold one, formed
by the first `k + 1` entries, and of `E`, the last entry. -/
theorem isPullback_fiberPower_reindex_castSucc (p : E ⟶ Y) (k : ℕ) :
    IsPullback (fiberPower.reindex p (Fin.castSucc : Fin (k + 1) → Fin (k + 2)))
      (fiberPower.proj p (Fin.last (k + 1))) (fiberPower.proj p (0 : Fin (k + 1)) ≫ p) p := by
  refine IsPullback.of_forall_isPullback_app fun A ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun x y h ↦ fiberPower.obj_ext_proj fun j ↦ ?_,
      fun x e h ↦ ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, fiberPower.reindex_proj_assoc,
      fiberPower.condition p (Fin.castSucc 0) (Fin.last (k + 1))]
  · induction j using Fin.lastCases with
    | last => exact h.2
    | cast j =>
      rw [fiberPower.proj_app_apply, fiberPower.proj_app_apply,
        ← fiberPowerObjEquiv_reindex_app_val, ← fiberPowerObjEquiv_reindex_app_val, h.1]
  · let z := fiberPowerObjEquiv p _ A x
    have hz (i : Fin (k + 1)) : p.app A (z.val i) = p.app A e := (z.property i 0).trans <| by
      simpa only [NatTrans.comp_app, types_comp_apply, fiberPower.proj_app_apply] using h
    let e' : { f : Fin (k + 2) → E.obj A // ∀ i j, p.app A (f i) = p.app A (f j) } :=
      ⟨Fin.snoc (α := fun _ ↦ E.obj A) z.val e, fun i j ↦ by
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [hz]⟩
    refine ⟨(fiberPowerObjEquiv p _ A).symm e', fiberPower.obj_ext_proj fun j ↦ ?_, ?_⟩
    · rw [fiberPower.proj_app_apply, fiberPower.proj_app_apply, fiberPowerObjEquiv_reindex_app_val,
        Equiv.apply_symm_apply]
      exact Fin.snoc_castSucc (α := fun _ ↦ E.obj A) _ _ _
    · rw [fiberPower.proj_app_apply, Equiv.apply_symm_apply]
      exact Fin.snoc_last (α := fun _ ↦ E.obj A) _ _

/-- The projection from a fibre power with one factor is an isomorphism. -/
instance (p : E ⟶ Y) {J : Type} [Unique J] (j : J) : IsIso (fiberPower.proj p j) := by
  refine ⟨fiberPower.lift (fun _ ↦ 𝟙 E) (fun _ _ ↦ rfl), fiberPower.hom_ext_proj fun i ↦ ?_,
    fiberPower.lift_proj _ _ j⟩
  rw [Subsingleton.elim i j, Category.assoc, fiberPower.lift_proj, Category.comp_id,
    Category.id_comp]

/-- Let `W` be a property of maps of functors `C ⥤ Type w` stable under base change and composition,
and `X : C ⥤ B`. If `p : E ⟶ Y` has `W` after restriction along `X`, so has the map
`E ×_Y ⋯ ×_Y E ⟶ Y` from every fibre power of `p` with at least one factor. -/
theorem _root_.CategoryTheory.MorphismProperty.whiskerLeft_fiberPower_proj_comp
    {C : Type*} [Category* C] (W : MorphismProperty (C ⥤ Type w)) [W.IsStableUnderBaseChange]
    [W.IsStableUnderComposition] (X : C ⥤ B) (p : E ⟶ Y) (hp : W (Functor.whiskerLeft X p))
    {k : ℕ} (j : Fin (k + 1)) :
    W (Functor.whiskerLeft X (fiberPower.proj p j ≫ p)) := by
  rw [fiberPower.condition p j 0]
  induction k with
  | zero =>
    rw [Functor.whiskerLeft_comp]
    have : IsIso (Functor.whiskerLeft X (fiberPower.proj p (0 : Fin 1))) :=
      inferInstanceAs (IsIso (((Functor.whiskeringLeft C B (Type w)).obj X).map _))
    exact (W.cancel_left_of_respectsIso _ _).2 hp
  | succ k ih =>
    have h := W.comp_mem _ _ (W.of_isPullback ((isPullback_fiberPower_reindex_castSucc p k).map
      ((Functor.whiskeringLeft C B (Type w)).obj X)).flip hp) (ih 0)
    rwa [Functor.whiskeringLeft_obj_map, ← Functor.whiskerLeft_comp, fiberPower.reindex_proj_assoc]
      at h

/-- The `J`-fold fibre power of a map of sets, as a functor of the map, is corepresented by the map
from `J` to a point: a map from it to `f` is a family of points of the source of `f` with the same
image. In particular it preserves limits. -/
instance isCorepresentable_fiberPower_leftToRight (J : Type) [Nonempty J] :
    (fiberPower (Arrow.leftToRight (C := Type w)) J).IsCorepresentable := by
  let K : Arrow (Type w) := Arrow.mk (↾fun _ : ULift.{w} J ↦ PUnit.unit.{w + 1})
  let j₀ : J := Classical.arbitrary J
  -- by definition, `Arrow.leftFunc.obj f` is the source of `f` and `Arrow.leftToRight.app f` is
  -- `f.hom`; a map `g : K ⟶ f` is a square whose lower side is a point of the target of `f`
  let e (f : Arrow (Type w)) : (K ⟶ f) ≃ { e : J → Arrow.leftFunc.obj f //
      ∀ i j : J, Arrow.leftToRight.app f (e i) = Arrow.leftToRight.app f (e j) } :=
    { toFun g := ⟨fun j ↦ g.left ⟨j⟩, fun i j ↦
        (ConcreteCategory.congr_hom g.w ⟨i⟩).trans (ConcreteCategory.congr_hom g.w ⟨j⟩).symm⟩
      invFun e := Arrow.homMk (↾fun j ↦ e.val j.down) (↾fun _ ↦ f.hom (e.val j₀))
        (by ext j; exact e.property _ _)
      left_inv g := by
        ext x
        · rfl
        · exact ConcreteCategory.congr_hom g.w ⟨j₀⟩
      right_inv _ := rfl }
  refine ⟨K, ⟨{ homEquiv := fun {f} ↦ (e f).trans (fiberPowerObjEquiv Arrow.leftToRight J f).symm,
                homEquiv_comp := fun {f f'} g h ↦ ?_ }⟩⟩
  refine fiberPower.obj_ext_proj fun j ↦ ?_
  rw [fiberPower.proj_app_apply, fiberPower.proj_app_apply, fiberPowerObjEquiv_map_val]
  simp [e]

end Projections

end TauCeti.CategoryTheory.Limits
