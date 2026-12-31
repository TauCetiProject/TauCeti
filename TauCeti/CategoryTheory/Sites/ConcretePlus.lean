/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Equality in the plus construction

Two sections have the same image in the plus construction exactly when their restrictions
agree on a covering sieve. For module-valued presheaves this gives a criterion for the image
of a section to vanish.
-/

public section

open CategoryTheory Limits Opposite

universe u v w w' t

namespace CategoryTheory.GrothendieckTopology.Plus

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {D : Type w} [Category.{w'} D] {FD : D → D → Type*} {CD : D → Type t}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{t} D FD]
variable [∀ {X : C} (S : J.Cover X),
    PreservesLimitsOfShape (WalkingMulticospan S.shape) (forget D)]
  [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D]
  [∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
  [∀ X : C, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget D)]

/-- Sections have the same image in the plus construction precisely when they agree on a
covering sieve. -/
theorem toPlus_apply_eq_iff (P : Cᵒᵖ ⥤ D) {V : C} (x y : ToType (P.obj (op V))) :
    (J.toPlus P).app (op V) x = (J.toPlus P).app (op V) y ↔
      ∃ S : J.Cover V, ∀ I : S.Arrow, P.map I.f.op x = P.map I.f.op y := by
  constructor
  · intro h
    simp only [toPlus_eq_mk, eq_mk_iff_exists] at h
    obtain ⟨S, h₁, h₂, hS⟩ := h
    refine ⟨S, fun I ↦ ?_⟩
    have hSI := congrArg (fun e : Meq P S ↦ e I) hS
    simpa only [Meq.refine_apply, Meq.mk_apply] using hSI
  · rintro ⟨S, hS⟩
    rw [toPlus_mk S x, toPlus_mk S y]
    congr 1
    apply Meq.ext
    intro I
    exact hS I

section Modules

variable {k : Type*} [Ring k] [∀ {X : C} (S : J.Cover X),
    PreservesLimitsOfShape (WalkingMulticospan S.shape) (forget (ModuleCat.{w} k))]
  [∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ (ModuleCat.{w} k)]
  [∀ (P : Cᵒᵖ ⥤ ModuleCat.{w} k) (X : C) (S : J.Cover X),
    HasMultiequalizer (S.index P)]
  [∀ X : C, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget (ModuleCat.{w} k))]

/-- A module section maps to zero in the plus construction precisely when it vanishes
on a covering sieve. -/
theorem toPlus_apply_eq_zero_iff (P : Cᵒᵖ ⥤ ModuleCat.{w} k) {V : C}
    (x : P.obj (op V)) :
    (J.toPlus P).app (op V) x = 0 ↔
      ∃ S : J.Cover V, ∀ I : S.Arrow, P.map I.f.op x = 0 := by
  have h₁ : (J.toPlus P).app (op V) (0 : P.obj (op V)) = 0 :=
    map_zero (ConcreteCategory.hom ((J.toPlus P).app (op V)))
  have h₂ {W : C} (f : W ⟶ V) : P.map f.op (0 : P.obj (op V)) = 0 :=
    map_zero (ConcreteCategory.hom (P.map f.op))
  simpa only [h₁, h₂] using (toPlus_apply_eq_iff J P x 0)

end Modules

end CategoryTheory.GrothendieckTopology.Plus
