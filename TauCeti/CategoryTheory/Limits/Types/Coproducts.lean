/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coproducts in the category of types

This file records:

* the colimit cofan presenting a type `M : Type u` as the coproduct of `M` copies of
  `PUnit.{u + 1}` (`TauCeti.Types.isColimitPUnitCofan`), and
* the pointwise disjoint union (sigma) functor `TauCeti.Types.sigmaFunctor`, its canonical
  inclusions `TauCeti.Types.sigmaFunctorInl`, and `TauCeti.Types.isColimitCofanSigma`, showing
  that it is the categorical coproduct in `C ⥤ Type u`.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.Types

/-- A type `M : Type u` is the categorical coproduct of `M` copies of `PUnit.{u + 1}` via the
singleton-picking inclusions `m ↦ (fun _ ↦ m)`. -/
noncomputable def isColimitPUnitCofan (M : Type u) :
    IsColimit (Cofan.mk M (fun m ↦ TypeCat.ofHom (fun _ : PUnit.{u + 1} ↦ m))) :=
  Cofan.IsColimit.mk _ (fun s ↦ TypeCat.ofHom fun m ↦ s.inj m PUnit.unit)
    (fun s m ↦ by ext ⟨⟩; rfl)
    (fun s f hf ↦ by ext m; exact congrArg (fun g ↦ g PUnit.unit) (hf m))

/-- The universal map out of `isColimitPUnitCofan M` sends `m : M` to `s.inj m PUnit.unit`. -/
@[simp]
theorem isColimitPUnitCofan_desc (M : Type u)
    (s : Cofan (fun _ : M ↦ PUnit.{u + 1})) :
    (isColimitPUnitCofan M).desc s = TypeCat.ofHom fun m ↦ s.inj m PUnit.unit :=
  (rfl)

/-- The universal map out of `isColimitPUnitCofan M` evaluates at `m : M` by applying the `m`-th
injection of the target cofan to `PUnit.unit`. -/
theorem isColimitPUnitCofan_desc_apply (M : Type u)
    (s : Cofan (fun _ : M ↦ PUnit.{u + 1})) (m : M) :
    (isColimitPUnitCofan M).desc s m = s.inj m PUnit.unit :=
  (rfl)


section FunctorCategory

variable {C : Type*} [Category* C]

/-- The pointwise disjoint union (sigma) functor `B ↦ Σ j, (X j).obj B` of a family
`X : J → C ⥤ Type u`. -/
@[expose] def sigmaFunctor {J : Type u} (X : J → C ⥤ Type u) : C ⥤ Type u where
  obj B := Σ j : J, (X j).obj B
  map g := TypeCat.ofHom fun p ↦ ⟨p.fst, (X p.fst).map g p.snd⟩

/-- Objects of `sigmaFunctor X` are dependent pairs `Σ j, (X j).obj B`. -/
lemma sigmaFunctor_obj {J : Type u} (X : J → C ⥤ Type u) (B : C) :
    (sigmaFunctor X).obj B = Σ j : J, (X j).obj B :=
  rfl

/-- Applying `(sigmaFunctor X).map g` maps the second component via `(X j).map g`. -/
@[simp]
lemma sigmaFunctor_map_apply {J : Type u} (X : J → C ⥤ Type u) {B₁ B₂ : C} (g : B₁ ⟶ B₂)
    (j : J) (x : (X j).obj B₁) :
    (sigmaFunctor X).map g ⟨j, x⟩ = ⟨j, (X j).map g x⟩ :=
  rfl

/-- The `j`-th coproduct inclusion `X j ⟶ sigmaFunctor X`. -/
@[expose] def sigmaFunctorInl {J : Type u} (X : J → C ⥤ Type u) (j : J) : X j ⟶ sigmaFunctor X where
  app _ := TypeCat.ofHom fun x ↦ ⟨j, x⟩

/-- Evaluating `sigmaFunctorInl X j` at `x` gives `⟨j, x⟩`. -/
@[simp]
lemma sigmaFunctorInl_app {J : Type u} (X : J → C ⥤ Type u) (j : J) (B : C) (x : (X j).obj B) :
    (sigmaFunctorInl X j).app B x = ⟨j, x⟩ :=
  rfl

/-- The pointwise sigma functor `sigmaFunctor X` with inclusions `sigmaFunctorInl X` is a
coproduct of the family `X` in `C ⥤ Type u`. -/
noncomputable def isColimitCofanSigma {J : Type u} (X : J → C ⥤ Type u) :
    IsColimit (Cofan.mk (sigmaFunctor X) (sigmaFunctorInl X)) := by
  refine evaluationJointlyReflectsColimits _ fun B ↦
    (isColimitMapCoconeCofanMkEquiv ((evaluation C _).obj B) _ _).symm
      ((Cofan.isColimit_cofanTypes_iff _).mp (CofanTypes.isColimit_mk _ ?_ ?_ ?_)).some
  · exact fun p ↦ ⟨p.fst, p.snd, rfl⟩
  · exact fun _ _ _ h ↦ by cases h; rfl
  · exact fun _ _ _ _ h ↦ by cases h; rfl

end FunctorCategory

end TauCeti.Types
