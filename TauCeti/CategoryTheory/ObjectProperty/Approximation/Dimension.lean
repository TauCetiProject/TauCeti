/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special

/-!
# Dimension shifting along approximations

Suppose every object of a class `Q` is the target of an epimorphism from `P` with kernel
again in `Q`. For objects of finite projective dimension, left orthogonality to `P`
then implies left orthogonality to `Q`. Taking `Q` to be the positive right orthogonal
of `P` gives a criterion for the epimorphism to split, and hence for membership in `P`
when `P` is closed under retracts. The dual criterion uses finite injective dimension.

These criteria identify all summands needed in the inverse Auslander–Reiten correspondence.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Limits TauCeti

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {P Q : ObjectProperty C} {M : C} {n : ℕ}

/-- If `Q` admits arbitrarily many resolution steps by `P`, an object of finite projective
dimension left orthogonal to `P` is left orthogonal to `Q`. -/
theorem positiveExtLeftOrthogonal_of_exists_epi
    (h : ∀ ⦃Y⦄, Q Y → ∃ (B : C) (p : B ⟶ Y), P B ∧ Epi p ∧ Q (kernel p))
    (hd : HasProjectiveDimensionLE M n) (hM : P.positiveExtLeftOrthogonal.{w} M) :
    Q.positiveExtLeftOrthogonal.{w} M := by
  suffices ∀ k i : ℕ, n ≤ i + k → Q.extLeftOrthogonal.{w} (i + 1) M from
    positiveExtLeftOrthogonal_iff.2 fun i ↦ this n i (Nat.le_add_left _ _)
  intro k
  induction k with
  | zero =>
    intro i hi
    exact extLeftOrthogonal_iff.2 fun _ _ e ↦
      e.eq_zero_of_hasProjectiveDimensionLT (n + 1) (Nat.succ_le_succ hi)
  | succ k ih =>
    intro i hi
    refine extLeftOrthogonal_iff.2 ?_
    intro Y hY e
    obtain ⟨B, p, hB, _, hK⟩ := h hY
    change P (ShortComplex.kernelSequence p).X₂ at hB
    obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₃ M (kernelSequence_shortExact p) e rfl
      (extLeftOrthogonal_iff.1 (ih (i + 1) (by omega)) hK _)
    rw [extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 hM i) hB a]
    apply Ext.zero_comp

/-- If `Q` admits arbitrarily many coresolution steps by `P`, an object of finite injective
dimension right orthogonal to `P` is right orthogonal to `Q`. -/
theorem positiveExtRightOrthogonal_of_exists_mono
    (h : ∀ ⦃Y⦄, Q Y → ∃ (B : C) (i : Y ⟶ B), P B ∧ Mono i ∧ Q (cokernel i))
    (hd : HasInjectiveDimensionLE M n) (hM : P.positiveExtRightOrthogonal.{w} M) :
    Q.positiveExtRightOrthogonal.{w} M := by
  suffices ∀ k i : ℕ, n ≤ i + k → Q.extRightOrthogonal.{w} (i + 1) M from
    positiveExtRightOrthogonal_iff.2 fun i ↦ this n i (Nat.le_add_left _ _)
  intro k
  induction k with
  | zero =>
    intro i hi
    exact extRightOrthogonal_iff.2 fun _ _ e ↦
      e.eq_zero_of_hasInjectiveDimensionLT (n + 1) (Nat.succ_le_succ hi)
  | succ k ih =>
    intro i hi
    refine extRightOrthogonal_iff.2 ?_
    intro Y hY e
    obtain ⟨B, j, hB, _, hK⟩ := h hY
    change P (ShortComplex.cokernelSequence j).X₂ at hB
    obtain ⟨a, rfl⟩ := Ext.contravariant_sequence_exact₁ (cokernelSequence_shortExact j) M e
      (Nat.one_add (i + 1)) (extRightOrthogonal_iff.1 (ih (i + 1) (by omega)) hK _)
    rw [extRightOrthogonal_iff.1 (positiveExtRightOrthogonal_iff.1 hM i) hB a]
    apply Ext.comp_zero

variable [P.IsStableUnderRetracts]

/-- Suppose every object in the right orthogonal of `P` admits an epimorphism from `P` with
kernel in that orthogonal. An object of finite projective dimension in both orthogonals
then belongs to `P`. -/
theorem prop_of_hasProjectiveDimensionLE_of_exists_epi
    (h : ∀ ⦃Y⦄, P.positiveExtRightOrthogonal.{w} Y → ∃ (B : C) (p : B ⟶ Y),
      P B ∧ Epi p ∧ P.positiveExtRightOrthogonal.{w} (kernel p))
    (hd : HasProjectiveDimensionLE M n) (hL : P.positiveExtLeftOrthogonal.{w} M)
    (hR : P.positiveExtRightOrthogonal.{w} M) : P M := by
  obtain ⟨B, p, hB, _, hK⟩ := h hR
  have hp := (kernelSequence_shortExact p).isRightApproximation
    (P.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal B hB)
    (P.positiveExtRightOrthogonal.le_extRightOrthogonal_positiveExtLeftOrthogonal 0 _ hK)
  obtain ⟨s, hs⟩ := hp.factors (positiveExtLeftOrthogonal_of_exists_epi h hd hL) (𝟙 M)
  exact P.prop_of_retract ⟨s, p, hs⟩ hB

/-- Suppose every object in the left orthogonal of `P` admits a monomorphism into `P` with
cokernel in that orthogonal. An object of finite injective dimension in both orthogonals
then belongs to `P`. -/
theorem prop_of_hasInjectiveDimensionLE_of_exists_mono
    (h : ∀ ⦃Y⦄, P.positiveExtLeftOrthogonal.{w} Y → ∃ (B : C) (i : Y ⟶ B),
      P B ∧ Mono i ∧ P.positiveExtLeftOrthogonal.{w} (cokernel i))
    (hd : HasInjectiveDimensionLE M n) (hL : P.positiveExtLeftOrthogonal.{w} M)
    (hR : P.positiveExtRightOrthogonal.{w} M) : P M := by
  obtain ⟨B, i, hB, _, hK⟩ := h hL
  have hi := (cokernelSequence_shortExact i).isLeftApproximation
    (P.le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal B hB)
    (P.positiveExtLeftOrthogonal.le_extLeftOrthogonal_positiveExtRightOrthogonal 0 _ hK)
  obtain ⟨r, hr⟩ := hi.factors (positiveExtRightOrthogonal_of_exists_mono h hd hR) (𝟙 M)
  exact P.prop_of_retract ⟨i, r, hr⟩ hB

end CategoryTheory.ObjectProperty
