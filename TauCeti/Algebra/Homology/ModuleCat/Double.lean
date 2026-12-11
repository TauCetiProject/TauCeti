/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Double

/-!
# Two-term complexes of modules and scalars

This file collects facts about Mathlib's two-term complexes `HomologicalComplex.double φ h` of
modules that involve scalar multiplication.

## Main results

* `HomologicalComplex.isSMulRegular_double_X`: multiplication by `f` is injective on the terms of
  a two-term complex if it is on its two nonzero terms.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex

section Ring

variable {R : Type u} [Ring R] {X₀ X₁ : ModuleCat.{v} R} (φ : X₀ ⟶ X₁) {ι : Type*}
  {c : ComplexShape ι} {i₀ i₁ : ι} (h : c.Rel i₀ i₁) {f : R}

/-- Multiplication by `f` is injective on every term of the two-term complex `[X₀ --φ--> X₁]` when
it is injective on `X₀` and on `X₁`. -/
lemma isSMulRegular_double_X (h₀ : IsSMulRegular X₀ f) (h₁ : IsSMulRegular X₁ f) (k : ι) :
    IsSMulRegular ((double φ h).X k) f := by
  by_cases hk₀ : k = i₀
  · subst hk₀
    exact h₀.of_injective (doubleXIso₀ φ h).toLinearEquiv
      (doubleXIso₀ φ h).toLinearEquiv.injective
  by_cases hk₁ : k = i₁
  · subst hk₁
    exact h₁.of_injective (doubleXIso₁ φ h (Ne.symm hk₀)).toLinearEquiv
      (doubleXIso₁ φ h (Ne.symm hk₀)).toLinearEquiv.injective
  have := ModuleCat.isZero_iff_subsingleton.1 (isZero_double_X φ h k hk₀ hk₁)
  exact fun _ _ _ ↦ Subsingleton.elim _ _

end Ring

end HomologicalComplex
