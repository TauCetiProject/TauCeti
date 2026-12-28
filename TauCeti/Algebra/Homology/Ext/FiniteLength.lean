/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import TauCeti.CategoryTheory.Abelian.Length
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Vanishing of `Ext` on finite-length objects

In an abelian category, vanishing of `Extⁿ(-, Y)` or `Extⁿ(X, -)` is closed under extensions.
Consequently, if `Extⁿ(S, T)` vanishes for all pairs of simple objects `S` and `T`, then
`Extⁿ(X, Y)` vanishes for all objects `X` and `Y` of finite length.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Vanishing of `Extⁿ(-, Y)` is closed under extensions. -/
theorem subsingleton_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact) (Y : C) (n : ℕ)
    [Subsingleton (Ext.{w} S.X₁ Y n)] [Subsingleton (Ext.{w} S.X₃ Y n)] :
    Subsingleton (Ext.{w} S.X₂ Y n) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun a ↦ ?_
  obtain ⟨c, hc⟩ := Ext.contravariant_sequence_exact₂ hS Y a (Subsingleton.elim _ _)
  rw [← hc, Subsingleton.elim c 0, Ext.comp_zero]

/-- Vanishing of `Extⁿ(X, -)` is closed under extensions. -/
theorem subsingleton_of_shortExact_right (X : C) {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    [Subsingleton (Ext.{w} X S.X₁ n)] [Subsingleton (Ext.{w} X S.X₃ n)] :
    Subsingleton (Ext.{w} X S.X₂ n) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun a ↦ ?_
  obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₂ X hS a (Subsingleton.elim _ _)
  rw [← hc, Subsingleton.elim c 0, Ext.zero_comp]

/-- If `Extⁿ(S, T)` vanishes for every pair of simple objects, then `Extⁿ(X, Y)` vanishes for
every pair of finite-length objects. -/
theorem subsingleton_of_length_ne_top {n : ℕ}
    (hsimple : ∀ ⦃S T : C⦄, Simple S → Simple T → Subsingleton (Ext.{w} S T n))
    {X Y : C} (hX : length X ≠ ⊤) (hY : length Y ≠ ⊤) :
    Subsingleton (Ext.{w} X Y n) := by
  have hleft : ∀ ⦃T : C⦄, Simple T → Subsingleton (Ext.{w} X T n) := fun T hT ↦
    induction_of_length_ne_top
      (fun Z hZ ↦ TauCeti.subsingleton_ext_of_isZero_left hZ T n)
      (fun S hS _ ih hS₃ ↦
        have := ih
        have := hsimple hS₃ hT
        subsingleton_of_shortExact_left hS T n)
      hX
  exact induction_of_length_ne_top
    (fun Z hZ ↦ TauCeti.subsingleton_ext_of_isZero_right X hZ n)
    (fun S hS _ ih hS₃ ↦
      have := ih
      have := hleft hS₃
      subsingleton_of_shortExact_right X hS n)
    hY

end CategoryTheory.Abelian.Ext
