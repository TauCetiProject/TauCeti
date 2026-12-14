/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import TauCeti.Algebra.Homology.Ext.Opposite
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# Detecting finite homological dimensions by Ext

For an object of finite projective dimension, testing Ext against projectives suffices
to bound its projective dimension. Indeed, if Ext vanishes against projectives in a given
degree, a projective presentation of the second argument embeds that Ext group into the
next one with the kernel as second argument. The dual test uses injectives.
-/

public section

namespace CategoryTheory

open Abelian Opposite

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}

/-- For `X` of finite projective dimension, its projective dimension is at most `n` iff
`Ext X P i` vanishes for every projective `P` and every `i > n`. -/
theorem hasProjectiveDimensionLE_iff_ext_eq_zero_of_projective [EnoughProjectives C]
    (hd : projectiveDimension X < ⊤) (n : ℕ) :
    HasProjectiveDimensionLE X n ↔
      ∀ i : ℕ, n < i → ∀ (P : C) [Projective P], ∀ e : Ext.{w} X P i, e = 0 := by
  refine ⟨fun _ _ hi _ _ e ↦ e.eq_zero_of_hasProjectiveDimensionLT (n + 1) hi, fun h ↦ ?_⟩
  obtain ⟨d, hd⟩ := (projectiveDimension_ne_top_iff X).1 hd.ne
  suffices ∀ k : ℕ, HasProjectiveDimensionLE X (n + k) → HasProjectiveDimensionLE X n from
    this d (hasProjectiveDimensionLT_of_ge X (d + 1) (n + d + 1) (by omega))
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro hk
    apply ih
    refine HasProjectiveDimensionLT.mk.{w} ?_
    intro i hi Y e
    obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₃ X (Projective.kernelShortComplex_shortExact Y)
      e rfl (Ext.eq_zero_of_hasProjectiveDimensionLT _ (n + (k + 1) + 1) (by omega))
    rw [h i (by omega) _ a, Ext.zero_comp]

/-- For `X` of finite injective dimension, its injective dimension is at most `n` iff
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
