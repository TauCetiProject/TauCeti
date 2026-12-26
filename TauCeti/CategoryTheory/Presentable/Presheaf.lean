/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Comma.CardinalArrow
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.Basic.Finite.Sigma

/-!
# Finite presheaves are finitely presentable

A presheaf of types on a finite category, all of whose values are finite, is finitely presentable:
its category of elements is finite, so it is a finite colimit of representable presheaves, and
these are finitely presentable.
-/

public section

universe u w

namespace CategoryTheory.Presheaf

open Limits

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- A presheaf with finite values on a finite category is finitely presentable. -/
theorem isFinitelyPresentable_of_finite {C : Type u} [SmallCategory C] [FinCategory C]
    (P : Cᵒᵖ ⥤ Type (max w u)) [∀ X, Finite (P.obj X)] :
    IsFinitelyPresentable.{max w u} P := by
  have : Finite Cᵒᵖ := .of_equiv C Opposite.equivToOpposite
  have : Finite P.Elements :=
    Finite.of_injective (β := Σ X, P.obj X) (fun x ↦ ⟨x.obj, x.val⟩) <| by
      rintro ⟨⟩ ⟨⟩ h
      cases h
      rfl
  have : Finite P.Elementsᵒᵖ := .of_equiv P.Elements Opposite.equivToOpposite
  have (x y : P.Elementsᵒᵖ) : Finite (x ⟶ y) :=
    Finite.of_injective (fun f ↦ (Functor.Elements.π P).map f.unop) fun _ _ h ↦
      Quiver.Hom.unop_inj ((Functor.Elements.π P).map_injective h)
  have : Finite (Arrow P.Elementsᵒᵖ) :=
    Finite.of_injective (β := Σ x y : P.Elementsᵒᵖ, x ⟶ y) (fun f ↦ ⟨f.left, f.right, f.hom⟩) <| by
      rintro ⟨⟩ ⟨⟩ h
      cases h
      rfl
  have : HasLimitsOfShape P.Elementsᵒᵖᵒᵖ (Type (max w u)) := inferInstance
  have (x : P.Elementsᵒᵖ) : IsCardinalPresentable
      (((Functor.Elements.π P).leftOp ⋙ uliftYoneda.{w}).obj x) Cardinal.aleph0.{max w u} := by
    dsimp only [Functor.comp_obj]
    infer_instance
  exact isCardinalPresentable_of_isColimit.{max w u} (Functor.Elements.uliftYonedaCocone.{w} P)
    (Functor.Elements.isColimitUliftYonedaCocone.{w} P) Cardinal.aleph0.{max w u}
    (by rwa [hasCardinalLT_aleph0_iff])

end CategoryTheory.Presheaf
