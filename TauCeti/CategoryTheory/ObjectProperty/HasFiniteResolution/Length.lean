/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal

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

open Abelian Limits Opposite ZeroObject

universe w v u

-- Use the same induction on the length in the category and its opposite.
private theorem length_iff_of_shift {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] {P : ObjectProperty C} (Q : ℕ → ObjectProperty C)
    (base : ∀ X, P.hasFiniteResolution X → (P X ↔ ∀ i : ℕ, Q (i + 1) X))
    (shift : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₂ →
      ∀ i : ℕ, Q (i + 2) S.X₃ ↔ Q (i + 1) S.X₁)
    {X : C} (hX : P.hasFiniteResolution X) (n : ℕ) :
    P.hasFiniteResolutionOfLength n X ↔ ∀ i : ℕ, n < i → Q i X := by
  induction n generalizing X with
  | zero =>
    rw [← hasFiniteResolutionOfLength.property, base X hX]
    exact ⟨fun h ↦ fun | 0, h₀ => (Nat.lt_irrefl 0 h₀).elim | i + 1, _ => h i,
      fun h i ↦ h (i + 1) (Nat.succ_pos i)⟩
  | succ n ih =>
    constructor
    · intro h i hi
      cases h with
      | succ S _ hS h₂ h₁ =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
        have hQ := (ih (hasFiniteResolutionOfLength.le_hasFiniteResolution _ h₁)).1 h₁
        exact (shift hS h₂ k).2 (hQ _ (Nat.lt_of_succ_lt_succ hi))
    · have step {S : ShortComplex C} (hS : S.ShortExact) (h₂ : P S.X₂)
          (h₁ : P.hasFiniteResolution S.X₁) (h : ∀ i : ℕ, n + 1 < i → Q i S.X₃) :
          P.hasFiniteResolutionOfLength (n + 1) S.X₃ := by
        refine .succ S n hS h₂ ((ih h₁).2 fun i hi ↦ ?_)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
        exact (shift hS h₂ j).1 (h _ (Nat.succ_lt_succ hi))
      obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hX
      cases h with
      | zero X h =>
        -- The two split sequences for the identity let us pad a length-zero resolution.
        let S := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)
        have hS : S.ShortExact :=
          ⟨⟨ShortComplex.HomologyData.ofIsColimitCokernelCofork S rfl _
            (cokernel.isColimitCoconeZeroCocone (𝟙 X)), isZero_zero C⟩⟩
        let T := ShortComplex.mk (0 : (0 : C) ⟶ X) (𝟙 X) (by simp)
        have hT : T.ShortExact :=
          ⟨⟨ShortComplex.HomologyData.ofIsLimitKernelFork T rfl _
            (kernel.isLimitConeZeroCone (𝟙 X)), isZero_zero C⟩⟩
        exact step hT h (hasFiniteResolution.of_shortExact hS h (hasFiniteResolution.le _ h))
      | succ S _ hS h₂ h₁ =>
        exact step hS h₂ (hasFiniteResolutionOfLength.le_hasFiniteResolution _ h₁)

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
  refine length_iff_of_shift (fun i ↦ (P.extRightOrthogonal.{w} i).op) ?_ ?_ hM n
  · intro X hX
    refine ⟨fun h ↦ positiveExtRightOrthogonal_iff.1 (hP _ h), fun h ↦ ?_⟩
    exact (P.hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq_self hP).le _
      ⟨hX, positiveExtRightOrthogonal_iff.2 h⟩
  · intro S hS h₂ i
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
  refine length_iff_of_shift P.extLeftOrthogonal.{w} ?_ ?_ hM n
  · intro X hX
    refine ⟨fun h ↦ positiveExtLeftOrthogonal_iff.1 (hP _ h), fun h ↦ ?_⟩
    exact (P.hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq_self hP).le _
      ⟨hX, positiveExtLeftOrthogonal_iff.2 h⟩
  · intro S hS h₂ i
    have h := positiveExtLeftOrthogonal_iff.1 (hP _ h₂)
    refine ⟨fun h₃ ↦ extLeftOrthogonal_prop_X₁_of_shortExact hS (h i) h₃, ?_⟩
    intro h₁
    rw [extLeftOrthogonal_iff]
    intro X hX e
    obtain ⟨a, rfl⟩ := Ext.contravariant_sequence_exact₃ hS X e
      (extLeftOrthogonal_iff.1 (h (i + 1)) hX _) (Nat.one_add (i + 1))
    rw [extLeftOrthogonal_iff.1 h₁ hX a, Ext.comp_zero]

end CategoryTheory.ObjectProperty
