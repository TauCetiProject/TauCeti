/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positive quantum integers

For positive parameters with nonzero defining denominator, positive-index symmetric quantum
integers are positive. This ensures positivity of the diagonal metrics on ladder modules.
For loop parameters at least two, the recurrence-defined quantum integers are positive as well.
An element greater than one of an ordered monoid with zero, for example the rational number `2`, is
a generic quantum parameter, and so is every element `q` of a linearly ordered division ring with
`q - q⁻¹ ≠ 0`.
-/

public section

namespace TauCeti

/-- An element greater than one of an ordered monoid with zero, for example of an ordered semiring,
is a generic quantum parameter. -/
theorem isGenericQuantumParameter_of_one_lt {M₀ : Type*} [MonoidWithZero M₀] [Preorder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] {q : M₀} (hq : 1 < q) : IsGenericQuantumParameter q :=
  isGenericQuantumParameter_iff.mpr
    ⟨(zero_le_one.trans_lt hq).ne', fun _ hn => (one_lt_pow₀ hq hn.ne').ne'⟩

/-- In a linearly ordered division ring, a parameter with nonzero denominator `q - q⁻¹` is
generic: the only roots of unity are `±1`, where this denominator vanishes. -/
theorem isGenericQuantumParameter_of_sub_inv_ne_zero {K : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K} (hd : q - q⁻¹ ≠ 0) : IsGenericQuantumParameter q := by
  refine isGenericQuantumParameter_iff.mpr ⟨fun h ↦ hd (by simp [h]), fun n hn h ↦ hd ?_⟩
  have habs : |q| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg q) hn.ne').mp (by rw [← abs_pow, h, abs_one])
  rcases (abs_eq zero_le_one).mp habs with rfl | rfl <;> norm_num

/-- The number `2` is a generic quantum parameter in `ℚ`. -/
theorem isGenericQuantumParameter_two : IsGenericQuantumParameter (2 : ℚ) :=
  isGenericQuantumParameter_of_one_lt one_lt_two

/-- Positive-index quantum integers are positive at positive parameters with nonzero
quantum-integer denominator. -/
theorem quantumInteger_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q : K} (hq : 0 < q) (hd : q - q⁻¹ ≠ 0) {n : ℕ} (hn : 0 < n) :
    0 < quantumInteger q n := by
  rw [quantumInteger_natCast_eq_sum hd]
  exact Finset.sum_pos (fun _ _ => zpow_pos hq _) (by simpa using Nat.ne_of_gt hn)

/-- At loop parameters at least two, all positive-index quantum integers are positive. -/
theorem qInt_pos_of_two_le {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {δ : R} (hδ : 2 ≤ δ) {n : ℕ} (hn : 0 < n) : 0 < qInt R δ n := by
  have h : ∀ k : ℕ, 0 ≤ qInt R δ k ∧ qInt R δ k < qInt R δ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < qInt R δ (k + 1) := lt_of_le_of_lt ih.1 ih.2
      constructor
      · exact hp.le
      · rw [Nat.add_assoc, one_add_one_eq_two, qInt_add_two]
        nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact lt_of_le_of_lt (h k).1 (h k).2

end TauCeti
