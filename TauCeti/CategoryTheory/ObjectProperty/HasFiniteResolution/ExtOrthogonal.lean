/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Positive Ext orthogonals and finite resolutions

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

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

/-- The positive right and left Ext orthogonals form a Galois connection between object properties
and their opposite order. -/
theorem gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal :
    GaloisConnection (OrderDual.toDual (α := ObjectProperty C) ∘ positiveExtRightOrthogonal.{w})
      (positiveExtLeftOrthogonal.{w} ∘ OrderDual.ofDual) := by
  intro P Q
  simp only [Function.comp_apply, ← OrderDual.ofDual_le_ofDual, OrderDual.ofDual_toDual]
  constructor
  · intro h X hX
    exact positiveExtLeftOrthogonal_iff.2 fun n ↦ extLeftOrthogonal_iff.2 fun Y hY e ↦
      extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 (h Y hY) n) hX e
  · intro h Y hY
    exact positiveExtRightOrthogonal_iff.2 fun n ↦ extRightOrthogonal_iff.2 fun X hX e ↦
      extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 (h X hX) n) hY e

/-- Enlarging an object property shrinks its positive right Ext orthogonal. -/
theorem antitone_positiveExtRightOrthogonal :
    Antitone (positiveExtRightOrthogonal.{w} (C := C)) :=
  gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.monotone_l

/-- Enlarging an object property shrinks its positive left Ext orthogonal. -/
theorem antitone_positiveExtLeftOrthogonal :
    Antitone (positiveExtLeftOrthogonal.{w} (C := C)) :=
  gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.dual.monotone_l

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
theorem positiveExtRightOrthogonal_hasFiniteCoresolution :
    (P.op.hasFiniteResolution.unop).positiveExtRightOrthogonal.{w} =
      P.positiveExtRightOrthogonal.{w} := by
  apply le_antisymm
  · exact antitone_positiveExtRightOrthogonal
      (unop_monotone (hasFiniteResolution.le (P := P.op)))
  · apply (gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal _
      (OrderDual.toDual P.positiveExtRightOrthogonal.{w})).2
    exact (unop_monotone (hasFiniteResolution.monotone
      (op_monotone P.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal))).trans
      P.positiveExtRightOrthogonal.hasFiniteCoresolution_positiveExtLeftOrthogonal_le

/-- Passing to objects with finite resolutions by objects satisfying `P` preserves the positive
left Ext orthogonal of `P`. -/
theorem positiveExtLeftOrthogonal_hasFiniteResolution :
    P.hasFiniteResolution.positiveExtLeftOrthogonal.{w} = P.positiveExtLeftOrthogonal.{w} := by
  apply le_antisymm
  · exact antitone_positiveExtLeftOrthogonal hasFiniteResolution.le
  · apply (gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal P.positiveExtLeftOrthogonal.{w}
      (OrderDual.toDual P.hasFiniteResolution)).1
    exact (hasFiniteResolution.monotone P.le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal)
      |>.trans P.positiveExtLeftOrthogonal.hasFiniteResolution_positiveExtRightOrthogonal_le

variable [P.IsStableUnderRetracts]

/-- A summand-closed, self-orthogonal class is recovered from its finite coresolutions
by taking the Ext-injectives. The first short exact sequence of a nontrivial coresolution
splits because the remaining cokernel itself admits a finite coresolution. -/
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

/-- A summand-closed, self-orthogonal class is recovered from its finite resolutions
by taking the Ext-projectives. The kernel of the first epimorphism has a finite
resolution, so the epimorphism splits. -/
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
