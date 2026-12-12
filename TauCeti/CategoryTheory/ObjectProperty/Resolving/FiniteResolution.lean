/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.ExtOrthogonal

/-!
# Finite (co)resolutions by objects in Ext orthogonals

For a resolving property `P`, a finite coresolution by objects in `P` and its positive
right Ext orthogonal gives membership in `P` and vanishing of Ext from `P` in degree one
higher than the length. If every object of `P` embeds into such an orthogonal object with
cokernel in `P`, this vanishing also characterizes existence of a coresolution of the given
length. The dual statements apply to a coresolving property and finite resolutions.

## References

* Maurice Auslander and Idun Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Opposite

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

/-- A length-`n` coresolution by objects in a resolving property `P` and in its positive
right Ext orthogonal implies membership in `P` and right Ext orthogonality in degree `n + 1`. -/
theorem hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal [P.IsARResolving]
    {n : ℕ} {M : Cᵒᵖ}
    (h : (P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolutionOfLength n M) :
    P M.unop ∧ P.extRightOrthogonal.{w} (n + 1) M.unop := by
  induction h with
  | zero M hM =>
    rw [op_iff, prop_inf_iff] at hM
    exact ⟨hM.1, positiveExtRightOrthogonal_iff.1 hM.2 0⟩
  | succ S n hS h₂ _ ih =>
    rw [op_iff, prop_inf_iff] at h₂
    refine ⟨IsARResolving.prop_X₁_of_shortExact hS.unop h₂.1 ih.1, ?_⟩
    rw [extRightOrthogonal_iff]
    intro X hX e
    obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₁ X hS.unop e
      (extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 h₂.2 (n + 1)) hX _)
      (n₀ := n + 1) rfl
    rw [extRightOrthogonal_iff.1 ih.2 hX a, Ext.zero_comp]

/-- If every object of a resolving property `P` embeds into an object of its positive right
Ext orthogonal with cokernel in `P`, a length-`n` coresolution by the intersection exists
exactly for the objects of `P` that are right Ext orthogonal in degree `n + 1`. -/
theorem hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal_iff [P.IsARResolving]
    (hstep : ∀ M, P M → ∃ (X Y : C) (f : M ⟶ Y) (g : Y ⟶ X) (zero : f ≫ g = 0),
      (ShortComplex.mk f g zero).ShortExact ∧ P.positiveExtRightOrthogonal.{w} Y ∧ P X)
    (n : ℕ) (M : C) :
    (P ⊓ P.positiveExtRightOrthogonal.{w}).op.hasFiniteResolutionOfLength n (op M) ↔
      P M ∧ P.extRightOrthogonal.{w} (n + 1) M := by
  refine ⟨P.hasFiniteCoresolutionOfLength_inf_positiveExtRightOrthogonal, ?_⟩
  induction n generalizing M with
  | zero =>
    rintro ⟨hM, h⟩
    exact .zero _ ⟨hM, P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal ▸ h⟩
  | succ n ih =>
    rintro ⟨hM, h⟩
    obtain ⟨X, Y, f, g, zero, hS, hY, hX⟩ := hstep M hM
    exact .succ (ShortComplex.mk f g zero).op n hS.op
      ⟨P.prop_X₂_of_shortExact hS hM hX, hY⟩
      (ih X ⟨hX, extRightOrthogonal_prop_X₃_of_shortExact hS h
        (positiveExtRightOrthogonal_iff.1 hY n)⟩)

/-- A length-`n` resolution by objects in a coresolving property `P` and in its positive
left Ext orthogonal implies membership in `P` and left Ext orthogonality in degree `n + 1`. -/
theorem hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal [P.IsARCoresolving]
    {n : ℕ} {M : C}
    (h : (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolutionOfLength n M) :
    P M ∧ P.extLeftOrthogonal.{w} (n + 1) M := by
  induction h with
  | zero M hM => exact ⟨hM.1, positiveExtLeftOrthogonal_iff.1 hM.2 0⟩
  | succ S n hS h₂ _ ih =>
    refine ⟨IsARCoresolving.prop_X₃_of_shortExact hS ih.1 h₂.1, ?_⟩
    rw [extLeftOrthogonal_iff]
    intro X hX e
    obtain ⟨a, rfl⟩ := Ext.contravariant_sequence_exact₃ hS X e
      (extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 h₂.2 (n + 1)) hX _)
      (Nat.one_add (n + 1))
    rw [extLeftOrthogonal_iff.1 ih.2 hX a, Ext.comp_zero]

/-- If every object of a coresolving property `P` is a quotient of an object of its positive
left Ext orthogonal with kernel in `P`, a length-`n` resolution by the intersection exists
exactly for the objects of `P` that are left Ext orthogonal in degree `n + 1`. -/
theorem hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal_iff [P.IsARCoresolving]
    (hstep : ∀ M, P M → ∃ (X Y : C) (f : Y ⟶ X) (g : X ⟶ M) (zero : f ≫ g = 0),
      (ShortComplex.mk f g zero).ShortExact ∧ P.positiveExtLeftOrthogonal.{w} X ∧ P Y)
    (n : ℕ) (M : C) :
    (P ⊓ P.positiveExtLeftOrthogonal.{w}).hasFiniteResolutionOfLength n M ↔
      P M ∧ P.extLeftOrthogonal.{w} (n + 1) M := by
  refine ⟨P.hasFiniteResolutionOfLength_inf_positiveExtLeftOrthogonal, ?_⟩
  induction n generalizing M with
  | zero =>
    rintro ⟨hM, h⟩
    exact .zero _ ⟨hM, P.extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal ▸ h⟩
  | succ n ih =>
    rintro ⟨hM, h⟩
    obtain ⟨X, Y, f, g, zero, hS, hX, hY⟩ := hstep M hM
    exact .succ (ShortComplex.mk f g zero) n hS
      ⟨P.prop_X₂_of_shortExact hS hY hM, hX⟩
      (ih Y ⟨hY, extLeftOrthogonal_prop_X₁_of_shortExact hS
        (positiveExtLeftOrthogonal_iff.1 hX n) h⟩)

end CategoryTheory.ObjectProperty
