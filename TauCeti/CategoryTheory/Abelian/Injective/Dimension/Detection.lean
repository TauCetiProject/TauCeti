/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import TauCeti.Algebra.Homology.Ext.Opposite
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Detection

/-!
# Detecting finite injective dimension by Ext

In an abelian category with enough injectives, suppose that `X` has finite
injective dimension. To bound this dimension, it suffices to test Ext against
injectives. We apply the projective dimension criterion in the opposite category
and transport the Ext groups back along the opposite equivalence.
-/

public section

namespace CategoryTheory

open Abelian Opposite

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}

/-- In an abelian category with enough injectives, let `X` have finite
injective dimension. This dimension is at most `n` iff
`Ext I X i` vanishes for every injective `I` and every `i > n`. -/
theorem hasInjectiveDimensionLE_iff_ext_eq_zero_of_injective [EnoughInjectives C]
    (hd : injectiveDimension X < ⊤) (n : ℕ) :
    HasInjectiveDimensionLE X n ↔
      ∀ i : ℕ, n < i → ∀ (I : C) [Injective I], ∀ e : Ext.{w} I X i, e = 0 := by
  refine ⟨fun _ _ hi _ _ e ↦ e.eq_zero_of_hasInjectiveDimensionLT (n + 1) hi, fun h ↦ ?_⟩
  let := HasExt.standard Cᵒᵖ
  rw [← hasProjectiveDimensionLE_op_iff, hasProjectiveDimensionLE_iff_ext_eq_zero_of_projective
    (by rwa [projectiveDimension_op])]
  intro i hi P _ e
  apply (Ext.opAddEquiv P.unop X i).symm.injective
  rw [map_zero]
  exact h i hi P.unop _

end CategoryTheory
