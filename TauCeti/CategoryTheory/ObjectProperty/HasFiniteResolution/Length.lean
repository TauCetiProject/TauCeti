/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.Shift

/-!
# Length of resolutions and coresolutions by a self-orthogonal class

Suppose `P` is closed under retracts and its objects have no positive extensions
by one another. Among objects already admitting a finite `P`-resolution, those with
a resolution of length at most `n` are detected by the vanishing of Ext into `P`
in every degree above `n`. There is a dual criterion for coresolutions.

The length-zero step is the intersection criterion of H. Krause,
*Homological Theory of Representations*, Lemma 7.1.6. Each further step is
dimension shifting along a short exact sequence with middle term in `P`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Opposite

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (P : ObjectProperty C) [P.IsStableUnderRetracts] {M : C}

/-- For a retract-closed self-orthogonal class `P` and an object `M` with a finite
`P`-coresolution, a length-`n` coresolution exists iff `Ext X M i` vanishes
for every `X` in `P` and every `i > n`. -/
theorem hasFiniteCoresolutionOfLength_iff_forall_extRightOrthogonal
    (hP : P ≤ P.positiveExtRightOrthogonal.{w}) (hM : P.op.hasFiniteResolution (op M))
    (n : ℕ) :
    P.op.hasFiniteResolutionOfLength n (op M) ↔
      ∀ i : ℕ, n < i → P.extRightOrthogonal.{w} i M := by
  refine P.op.hasFiniteResolutionOfLength_iff_of_shift
    (fun i ↦ (P.extRightOrthogonal.{w} i).op) ?_ ?_ hM n
  · intro X hX
    refine ⟨fun h ↦ positiveExtRightOrthogonal_iff.1 (hP _ h), fun h ↦ ?_⟩
    exact (P.hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq_self hP).le _
      ⟨hX, positiveExtRightOrthogonal_iff.2 h⟩
  · intro S hS h₂ _ i
    have h := positiveExtRightOrthogonal_iff.1 (hP _ h₂)
    refine ⟨fun h₁ ↦ extRightOrthogonal_prop_X₃_of_shortExact hS.unop h₁ (h i), ?_⟩
    intro h₃
    rw [op_iff, extRightOrthogonal_iff]
    intro X hX e
    obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₁ X hS.unop e
      (extRightOrthogonal_iff.1 (h (i + 1)) hX _) (n₀ := i + 1) rfl
    rw [extRightOrthogonal_iff.1 h₃ hX a, Ext.zero_comp]

/-- For a retract-closed self-orthogonal class `P` and an object `M` with a finite
`P`-resolution, a length-`n` resolution exists iff `Ext M X i` vanishes
for every `X` in `P` and every `i > n`. -/
theorem hasFiniteResolutionOfLength_iff_forall_extLeftOrthogonal
    (hP : P ≤ P.positiveExtLeftOrthogonal.{w}) (hM : P.hasFiniteResolution M)
    (n : ℕ) :
    P.hasFiniteResolutionOfLength n M ↔ ∀ i : ℕ, n < i → P.extLeftOrthogonal.{w} i M := by
  refine P.hasFiniteResolutionOfLength_iff_of_shift P.extLeftOrthogonal.{w} ?_ ?_ hM n
  · intro X hX
    refine ⟨fun h ↦ positiveExtLeftOrthogonal_iff.1 (hP _ h), fun h ↦ ?_⟩
    exact (P.hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq_self hP).le _
      ⟨hX, positiveExtLeftOrthogonal_iff.2 h⟩
  · intro S hS h₂ _ i
    have h := positiveExtLeftOrthogonal_iff.1 (hP _ h₂)
    refine ⟨fun h₃ ↦ extLeftOrthogonal_prop_X₁_of_shortExact hS (h i) h₃, ?_⟩
    intro h₁
    rw [extLeftOrthogonal_iff]
    intro X hX e
    obtain ⟨a, rfl⟩ := Ext.contravariant_sequence_exact₃ hS X e
      (extLeftOrthogonal_iff.1 (h (i + 1)) hX _) (Nat.one_add (i + 1))
    rw [extLeftOrthogonal_iff.1 h₁ hX a, Ext.comp_zero]

end CategoryTheory.ObjectProperty
