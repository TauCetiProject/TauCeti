/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import TauCeti.Algebra.Homology.Ext.Efface
import TauCeti.Algebra.Homology.Ext.Opposite
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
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
    -- Some epimorphism onto `X` kills `x`, so `x` comes from `Extᵐ` of its kernel.
    obtain ⟨A, a, _, ha⟩ := x.exists_epi_mk₀_comp_eq_zero
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ (TauCeti.kernelSequence_shortExact a) Y x
      ha (add_comm 1 m)
    exact (congrArg (Ext.comp _ · _) (ih y)).trans (Ext.comp_zero _ _ _ _ _)

/-- Suppose that every object `X` of an abelian category is a quotient of an object `P` such that
`Extⁿ(K, Y) = 0` for every subobject `K` of `P`. Then `Y` has injective dimension at most `n`. The
objects `P` may depend on `Y`, and need not be projective. -/
theorem hasInjectiveDimensionLE_of_forall_exists_epi {Y : C} (n : ℕ)
    (h : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧
      ∀ (K : C) (i : K ⟶ P) [Mono i], Subsingleton (Ext.{w} K Y n)) :
    HasInjectiveDimensionLE Y n := by
  refine (hasInjectiveDimensionLT_iff_forall_subsingleton_ext (n + 1)).2 fun X ↦
    subsingleton_of_forall_eq 0 fun x ↦ ?_
  -- Some epimorphism `a : A ⟶ X` kills `x`; refine it to an epimorphism `p ≫ a` from a good `P`.
  obtain ⟨A, a, _, ha⟩ := x.exists_epi_mk₀_comp_eq_zero
  obtain ⟨P, p, _, hP⟩ := h A
  have hpa : (Ext.mk₀ (p ≫ a)).comp x (zero_add _) = 0 := by
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, ha, Ext.comp_zero]
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃
    (TauCeti.kernelSequence_shortExact (p ≫ a)) Y x hpa (add_comm 1 n)
  exact (congrArg (Ext.comp _ · _) ((hP _ (Limits.kernel.ι (p ≫ a))).elim y 0)).trans
    (Ext.comp_zero _ _ _ _ _)

end CategoryTheory
