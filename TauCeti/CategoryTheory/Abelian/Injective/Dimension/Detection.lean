/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import TauCeti.Algebra.Homology.Ext.Efface
import TauCeti.Algebra.Homology.Ext.Opposite
import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Detection

/-!
# Detecting finite injective dimension by Ext

In an abelian category with enough injectives, suppose that `X` has finite
injective dimension. To bound this dimension, it suffices to test Ext against
injectives. We apply the projective dimension criterion in the opposite category
and transport the Ext groups back along the opposite equivalence.

Without enough injectives, `Y` has injective dimension less than `n` as soon as `Extⁿ(X, Y) = 0` for
all `X` (`CategoryTheory.hasInjectiveDimensionLT_iff_forall_subsingleton_ext`). It has injective
dimension at most `n` when every object `X` is a quotient of an object `P` all of whose subobjects
`K` have `Extⁿ(K, Y) = 0` (`CategoryTheory.hasInjectiveDimensionLE_of_forall_exists_epi`). This is a
dimension shift along `0 ⟶ K ⟶ P ⟶ X ⟶ 0`.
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

/-- An object `Y` has injective dimension less than `n` as soon as `Extⁿ(X, Y) = 0` for every `X`:
the vanishing in degree `n` propagates to all higher degrees, without enough injectives or
projectives. For `n = 1` this is `CategoryTheory.injective_iff_subsingleton_ext_one`. -/
theorem hasInjectiveDimensionLT_iff_forall_subsingleton_ext {Y : C} (n : ℕ) :
    HasInjectiveDimensionLT Y n ↔ ∀ X : C, Subsingleton (Ext.{w} X Y n) := by
  refine ⟨fun _ ↦ HasInjectiveDimensionLT.subsingleton Y n n le_rfl, fun h ↦ .mk fun m hm ↦ ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact fun X x ↦ (h X).elim _ _
  | succ m _ ih =>
    intro X x
    exact Ext.eq_zero_of_forall_exists_epi
      (fun E p _ ↦ ⟨E, 𝟙 E, inferInstance, fun y ↦ ih y⟩) x

/-- Suppose that every object `X` of an abelian category is a quotient of an object `P` such that
`Extⁿ(K, Y) = 0` for every subobject `K` of `P`. Then `Y` has injective dimension at most `n`. The
objects `P` may depend on `Y`, and need not be projective. -/
theorem hasInjectiveDimensionLE_of_forall_exists_epi {Y : C} (n : ℕ)
    (h : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧
      ∀ (K : C) (i : K ⟶ P) [Mono i], Subsingleton (Ext.{w} K Y n)) :
    HasInjectiveDimensionLE Y n := by
  refine (hasInjectiveDimensionLT_iff_forall_subsingleton_ext (n + 1)).2 fun X ↦
    subsingleton_of_forall_eq 0 (Ext.eq_zero_of_forall_exists_epi fun E p _ ↦ ?_)
  obtain ⟨P, q, _, hP⟩ := h E
  exact ⟨P, q, epi_comp q p, fun y ↦ (hP _ (Limits.kernel.ι (q ≫ p))).elim y 0⟩

end CategoryTheory
