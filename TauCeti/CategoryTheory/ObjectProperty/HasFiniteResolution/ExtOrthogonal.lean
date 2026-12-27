/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Positive Ext orthogonals and finite resolutions

A length-`n` resolution by objects in the positive left Ext orthogonal gives left orthogonality
in every degree greater than `n`. Dually, a coresolution by objects in the positive right Ext
orthogonal gives right orthogonality above its length.

The positive left Ext orthogonal is closed under finite coresolutions, and the positive right Ext
orthogonal is closed under finite resolutions. Via the Galois connection between the orthogonals,
passing to finite coresolutions preserves the positive right orthogonal, and passing to finite
resolutions preserves the positive left orthogonal. For a summand-closed self-orthogonal
class these identities also recover the original class from the objects it resolves
or coresolves.

## References

* H. Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  Lemma 7.1.6, for the two intersection identities.
-/

public section

universe w v u

namespace CategoryTheory.ObjectProperty

open Abelian Opposite

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

/-- A resolution by objects in the positive left Ext orthogonal of `P` gives left Ext
orthogonality to `P` in all degrees above the resolution length. -/
theorem extLeftOrthogonal_of_hasFiniteResolutionOfLength {W : ObjectProperty C} {n j : ℕ} {M : C}
    (h : W.hasFiniteResolutionOfLength n M) (hW : W ≤ P.positiveExtLeftOrthogonal.{w})
    (hj : n < j) : P.extLeftOrthogonal.{w} j M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  induction h with
  | zero M hM => exact positiveExtLeftOrthogonal_iff.1 (hW M hM) d
  | succ S k hS h₂ _ ih =>
    refine extLeftOrthogonal_iff.2 fun X hX e ↦ ?_
    obtain ⟨e', rfl⟩ := Ext.contravariant_sequence_exact₃ hS X e
      (extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 (hW _ h₂) (d + k + 1)) hX _)
      (Nat.one_add (d + k + 1))
    rw [extLeftOrthogonal_iff.1 ih hX e', Ext.comp_zero]

/-- A coresolution by objects in the positive right Ext orthogonal of `P` gives right Ext
orthogonality to `P` in all degrees above the coresolution length. -/
theorem extRightOrthogonal_of_hasFiniteCoresolutionOfLength {W : ObjectProperty C} {n j : ℕ}
    {M : Cᵒᵖ} (h : W.op.hasFiniteResolutionOfLength n M)
    (hW : W ≤ P.positiveExtRightOrthogonal.{w}) (hj : n < j) :
    P.extRightOrthogonal.{w} j M.unop := by
  let := HasExt.standard Cᵒᵖ
  have he := P.op.extLeftOrthogonal_of_hasFiniteResolutionOfLength h
    ((P.op_le_positiveExtLeftOrthogonal_iff W).2 hW) hj
  rwa [P.extLeftOrthogonal_op.{w} j, op_iff] at he

/-- Any object with a finite coresolution by objects in a positive left Ext orthogonal belongs to
that orthogonal. -/
theorem hasFiniteCoresolution_positiveExtLeftOrthogonal_le :
    (P.positiveExtLeftOrthogonal.{w}.op.hasFiniteResolution).unop ≤
      P.positiveExtLeftOrthogonal.{w} := by
  refine unop_monotone (Q := P.positiveExtLeftOrthogonal.{w}.op) ?_
  intro X hX
  rw [hasFiniteResolution_iff] at hX
  obtain ⟨_, h⟩ := hX
  induction h with
  | zero _ hX => exact hX
  | succ S _ hS h₂ _ ih =>
    exact positiveExtLeftOrthogonal_prop_X₁_of_shortExact hS.unop h₂ ih

/-- Any object with a finite resolution by objects in a positive right Ext orthogonal belongs to
that orthogonal. -/
theorem hasFiniteResolution_positiveExtRightOrthogonal_le :
    P.positiveExtRightOrthogonal.{w}.hasFiniteResolution ≤ P.positiveExtRightOrthogonal.{w} := by
  intro X hX
  rw [hasFiniteResolution_iff] at hX
  obtain ⟨_, h⟩ := hX
  induction h with
  | zero _ hX => exact hX
  | succ S _ hS h₂ _ ih =>
    exact positiveExtRightOrthogonal_prop_X₃_of_shortExact hS ih h₂

/-- Passing to objects with finite coresolutions by objects satisfying `P` preserves the positive
right Ext orthogonal of `P`. -/
@[simp]
theorem positiveExtRightOrthogonal_hasFiniteCoresolution :
    (P.op.hasFiniteResolution.unop).positiveExtRightOrthogonal.{w} =
      P.positiveExtRightOrthogonal.{w} := by
  apply le_antisymm
  · exact positiveExtRightOrthogonal_antitone
      (unop_monotone (hasFiniteResolution.le (P := P.op)))
  · apply (le_positiveExtRightOrthogonal_iff _ _).2
    exact (unop_monotone (hasFiniteResolution.monotone
      (op_monotone P.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal))).trans
      P.positiveExtRightOrthogonal.hasFiniteCoresolution_positiveExtLeftOrthogonal_le

/-- Passing to objects with finite resolutions by objects satisfying `P` preserves the positive
left Ext orthogonal of `P`. -/
@[simp]
theorem positiveExtLeftOrthogonal_hasFiniteResolution :
    P.hasFiniteResolution.positiveExtLeftOrthogonal.{w} = P.positiveExtLeftOrthogonal.{w} := by
  apply le_antisymm
  · exact positiveExtLeftOrthogonal_antitone hasFiniteResolution.le
  · apply (le_positiveExtRightOrthogonal_iff _ _).1
    exact (hasFiniteResolution.monotone P.le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal)
      |>.trans P.positiveExtLeftOrthogonal.hasFiniteResolution_positiveExtRightOrthogonal_le

/-- Finite `P`-coresolutions lie in the positive left orthogonal of the positive right
orthogonal of `P`. -/
theorem hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal :
    P.op.hasFiniteResolution.unop ≤ P.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal := by
  simpa only [positiveExtRightOrthogonal_hasFiniteCoresolution] using
    P.op.hasFiniteResolution.unop.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal.{w}

/-- Finite `P`-resolutions lie in the positive right orthogonal of the positive left
orthogonal of `P`. -/
theorem hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal :
    P.hasFiniteResolution ≤ P.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal := by
  simpa only [positiveExtLeftOrthogonal_hasFiniteResolution] using
    P.hasFiniteResolution.le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.{w}

/-- A length-`n` coresolution by `P` gives membership in the positive left Ext orthogonal
of the positive right Ext orthogonal of `P`. -/
theorem positiveExtLeftOrthogonal_positiveExtRightOrthogonal_of_hasFiniteCoresolutionOfLength
    {n : ℕ} {M : C}
    (h : P.op.hasFiniteResolutionOfLength n (op M)) :
    P.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal M :=
  P.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal M
    (hasFiniteResolutionOfLength.le_hasFiniteResolution _ h)

/-- A length-`n` resolution by `P` gives membership in the positive right Ext orthogonal
of the positive left Ext orthogonal of `P`. -/
theorem positiveExtRightOrthogonal_positiveExtLeftOrthogonal_of_hasFiniteResolutionOfLength
    {n : ℕ} {M : C}
    (h : P.hasFiniteResolutionOfLength n M) :
    P.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal M :=
  P.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal M
    (hasFiniteResolutionOfLength.le_hasFiniteResolution _ h)

variable [P.IsStableUnderRetracts]

/-- For retract-closed, self-orthogonal `P`, the objects with a finite coresolution by objects
satisfying `P` that also lie in the positive right Ext orthogonal of `P` are exactly those
satisfying `P`. -/
theorem hasFiniteCoresolution_inf_positiveExtRightOrthogonal_eq_self
    (hP : P ≤ P.positiveExtRightOrthogonal.{w}) :
    P.op.hasFiniteResolution.unop ⊓ P.positiveExtRightOrthogonal.{w} = P := by
  refine le_antisymm ?_ (le_inf (unop_monotone (hasFiniteResolution.le (P := P.op))) hP)
  rw [← P.positiveExtRightOrthogonal_hasFiniteCoresolution, ← ObjectProperty.op_monotone_iff]
  intro M hM
  rw [op_iff, prop_inf_iff, unop_iff, Opposite.op_unop] at hM
  obtain ⟨hM, he⟩ := hM
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hM
  cases h with
  | zero _ h => exact h
  | succ S _ hS h₂ h₁ =>
    have h₃ : P.op.hasFiniteResolution.unop S.X₁.unop :=
      hasFiniteResolutionOfLength.le_hasFiniteResolution _ h₁
    obtain ⟨r, hr⟩ := hS.unop.exists_f_comp_eq_of_ext_eq_zero
      (extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 he 0) h₃) (𝟙 _)
    exact P.prop_of_retract ⟨S.g.unop, r, hr⟩ h₂

/-- For retract-closed, self-orthogonal `P`, the objects with a finite resolution by objects
satisfying `P` that also lie in the positive left Ext orthogonal of `P` are exactly those
satisfying `P`. -/
theorem hasFiniteResolution_inf_positiveExtLeftOrthogonal_eq_self
    (hP : P ≤ P.positiveExtLeftOrthogonal.{w}) :
    P.hasFiniteResolution ⊓ P.positiveExtLeftOrthogonal.{w} = P := by
  refine le_antisymm ?_ (le_inf hasFiniteResolution.le hP)
  rw [← P.positiveExtLeftOrthogonal_hasFiniteResolution]
  rintro M ⟨hM, he⟩
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hM
  cases h with
  | zero _ h => exact h
  | succ S _ hS h₂ h₁ =>
    have hK := hasFiniteResolutionOfLength.le_hasFiniteResolution _ h₁
    obtain ⟨r, hr⟩ := hS.exists_f_comp_eq_of_ext_eq_zero
      (extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 he 0) hK) (𝟙 _)
    have : IsSplitMono S.f := IsSplitMono.mk' ⟨r, hr⟩
    have : IsSplitEpi S.g := hS.isSplitMono_f_iff_isSplitEpi_g.1 this
    exact P.prop_of_retract ⟨section_ S.g, S.g, IsSplitEpi.id S.g⟩ h₂

end CategoryTheory.ObjectProperty
