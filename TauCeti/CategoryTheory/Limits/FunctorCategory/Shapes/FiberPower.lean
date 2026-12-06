/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
public import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Types.Multiequalizer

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
(`TauCeti.CategoryTheory.Limits.fiberPowerObjEquiv`) via `Multifork.IsLimit.sectionsEquiv`.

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

/-- Evaluation of `(fiberPower p J).obj A` identifies sections with families `e : J → E.obj A`
whose entries have a common image under `p.app A`, via `Multifork.IsLimit.sectionsEquiv`. -/
noncomputable def fiberPowerObjEquiv (p : E ⟶ Y) (J : Type w') (A : C) :
    (fiberPower p J).obj A ≃ { e : J → E.obj A // ∀ i j : J, p.app A (e i) = p.app A (e j) } :=
  let hc := Multifork.isLimitMapOfPreserves (Multiequalizer.multifork (fiberPowerIndex p J))
    ((evaluation C (Type (max w w'))).obj A) (limit.isLimit (fiberPowerIndex p J).multicospan)
  (Multifork.IsLimit.sectionsEquiv hc).symm.trans
    { toFun s := ⟨fun j ↦ (s.val j).down, fun i j ↦ congr_arg ULift.down (s.property (i, j))⟩
      invFun e := ⟨fun j ↦ ULift.up (e.val j), fun r ↦ congr_arg ULift.up (e.property r.fst r.snd)⟩
      left_inv s := by cases s; rfl
      right_inv _ := Subtype.ext rfl }

/-- The `j`-th coordinate of `fiberPowerObjEquiv p J A e` is the `j`-th multiequalizer projection
evaluated at `e`, unlifted. -/
@[simp] theorem fiberPowerObjEquiv_apply_val (p : E ⟶ Y) (J : Type w') (A : C)
    (e : (fiberPower p J).obj A) (j : J) :
    (fiberPowerObjEquiv p J A e).val j =
      ((Multiequalizer.ι (fiberPowerIndex p J) j).app A e).down := by
  have h := Multifork.IsLimit.sectionsEquiv_symm_apply_val
    (Multifork.isLimitMapOfPreserves (Multiequalizer.multifork (fiberPowerIndex p J))
      ((evaluation C (Type (max w w'))).obj A) (limit.isLimit (fiberPowerIndex p J).multicospan))
    e j
  exact congr_arg ULift.down h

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
@[simp] theorem fiberPowerObjEquiv_map_val (p : E ⟶ Y) (J : Type w') {A A' : C} (g : A ⟶ A')
    (e : (fiberPower p J).obj A) (j : J) :
    (fiberPowerObjEquiv p J A' ((fiberPower p J).map g e)).val j =
      E.map g ((fiberPowerObjEquiv p J A e).val j) := by
  rw [fiberPowerObjEquiv_apply_val, fiberPowerObjEquiv_apply_val]
  exact congr_arg ULift.down (NatTrans.naturality_apply (Multiequalizer.ι (fiberPowerIndex p J) j)
    g e)

/-- Reindexing a fibre power along `σ : J' → J`, defined via `Multiequalizer.lift`. -/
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

@[simp] theorem fiberPower.reindex_id (p : E ⟶ Y) (J : Type w') :
    fiberPower.reindex p (id : J → J) = 𝟙 (fiberPower p J) :=
  Multiequalizer.hom_ext (fiberPowerIndex p J) _ _ fun j ↦ by
    rw [Category.id_comp]; exact fiberPower.reindex_ι p id j

@[simp] theorem fiberPower.reindex_comp (p : E ⟶ Y) {J₁ J₂ J₃ : Type w'}
    (σ : J₂ → J₁) (τ : J₃ → J₂) :
    fiberPower.reindex p (σ ∘ τ) = fiberPower.reindex p σ ≫ fiberPower.reindex p τ :=
  Multiequalizer.hom_ext (fiberPowerIndex p J₃) _ _ fun (j : J₃) ↦ by
    rw [Category.assoc]
    exact (fiberPower.reindex_ι p (σ ∘ τ) j).trans
      ((fiberPower.reindex_ι p σ (τ j)).symm.trans
        (congr_arg (fiberPower.reindex p σ ≫ ·) (fiberPower.reindex_ι p τ j).symm))

end TauCeti.CategoryTheory.Limits
