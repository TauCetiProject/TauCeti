/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Word.Correction

/-!
# A bounded number of factors for each word

Given a uniform degree bound, `exists_bounded_length` gives one length `k > 0` such
that every exponential word equals a word of length `k`. A geometric bound on the
original coefficients gives a uniform norm bound on the new generators.
The proof cancels successive coefficients until the product is the constant one.
`ExpCoordinates.exists_power_factors` uses this result to express elements of a
word ball as products of powers.
-/

public section

open Polynomial

open Subgroup IsNilpotent TauCeti

namespace TauCeti.ExpWord

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]
  [FiniteDimensional ℝ R] {A : Submodule ℝ R} {d : ℕ}
  (h1 : ‖(1 : R)‖ ≤ 1) (hn : ∀ x ∈ A, IsNilpotent x)
  (hd : ∀ (l : List A) (i : ℕ), d ≤ i → (word l).coeff i = 0)

private def BoundedLengthAt (A : Submodule ℝ R) (j : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
    ∀ l : List A, PosCoeffVanishesBelow j (word l) → GeometricCoeffBound (word l) M →
    ∃ b : List A, b.length = k ∧ WordBound b B ∧ word b = word l

include hn hd in
omit [FiniteDimensional ℝ R] in
private theorem boundedLengthAt_last : BoundedLengthAt A (d + 1) := by
  refine ⟨1, zero_lt_one, fun _ _ ↦ ⟨0, le_rfl, fun l hl _ ↦ ⟨[0], rfl, ?_, ?_⟩⟩⟩
  · simp
  simp only [word_cons, word_nil, Submodule.coe_zero, expPath_zero, mul_one]
  ext i
  cases i with
  | zero => rw [coeff_zero_word hn, AddMonoidAlgebra.coeff_one_zero]
  | succ i =>
    simp only [coeff_one, Nat.succ_ne_zero, ite_false]
    rcases le_total d (i + 1) with hi | hi
    · exact (hd l _ hi).symm
    · exact (posCoeffVanishesBelow_iff.mp hl _ i.succ_pos (Nat.lt_succ_of_le hi)).symm

include hn h1 in
private theorem boundedLengthAt_step {j : ℕ} (hj : 0 < j)
    (ih : BoundedLengthAt A (j + 1)) : BoundedLengthAt A j := by
  obtain ⟨k, hk, hk'⟩ := ih
  obtain ⟨r, hr⟩ := exists_word_of_leading hn hj
  refine ⟨k + r, by omega, fun M hM ↦ ?_⟩
  obtain ⟨B, hB, hb⟩ := hr (M ^ j) (pow_nonneg hM _)
  obtain ⟨C, hC, hc⟩ := hk' (M + r * B) (by positivity)
  refine ⟨max C B, le_max_of_le_left hC, fun l hl hL ↦ ?_⟩
  have hv : -(word l).coeff j ∈ leadingSpace hn hj :=
    Submodule.neg_mem _ ((mem_leadingSpace hn).mpr ⟨l, hl, rfl⟩)
  obtain ⟨m, hm, hm', hq, he⟩ := hb _ hv (by rw [norm_neg]; exact hL.norm_coeff_le j)
  have hlow : PosCoeffVanishesBelow (j + 1) (word (l ++ m)) := by
    rw [word_append, posCoeffVanishesBelow_iff]
    intro i hi hij
    rcases (Nat.lt_succ_iff.mp hij).eq_or_lt with rfl | hij'
    · rw [coeff_word_mul_of_posCoeffVanishesBelow hn hj hl, he, add_neg_cancel]
    exact posCoeffVanishesBelow_iff.mp (hl.mul hq) _ hi hij'
  have hbound : GeometricCoeffBound (word (l ++ m)) (M + r * B) := by
    rw [word_append, ← hm]
    exact hL.mul (hm'.geometricCoeffBound h1 hn)
  obtain ⟨b, hb, hb', he'⟩ := hc _ hlow hbound
  refine ⟨b ++ reverseNeg m, ?_, hb'.append hm'.reverseNeg, ?_⟩
  · rw [List.length_append, hb, length_reverseNeg, hm]
  rw [word_append, he', word_append, mul_assoc, word_mul_reverseNeg hn, mul_one]

include h1 hn hd in
/-- A fixed number of exponential paths suffices for all words. Uniform
coefficient bounds give uniform bounds on the new generators. -/
theorem exists_bounded_length :
    ∃ k : ℕ, 0 < k ∧ ∀ M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 ≤ B ∧
      ∀ l : List A, GeometricCoeffBound (word l) M →
      ∃ b : List A, b.length = k ∧ WordBound b B ∧ word b = word l := by
  have h : BoundedLengthAt A 1 :=
    Nat.decreasingInduction' (motive := BoundedLengthAt A)
      (fun _ _ hj ih ↦ boundedLengthAt_step h1 hn hj ih)
      (Nat.succ_le_succ (Nat.zero_le d)) (boundedLengthAt_last hn hd)
  obtain ⟨k, hk, hm⟩ := h
  refine ⟨k, hk, fun M hM ↦ ?_⟩
  obtain ⟨B, hB, hb⟩ := hm M hM
  exact ⟨B, hB, fun l ↦ hb l (posCoeffVanishesBelow_one_left _)⟩

end TauCeti.ExpWord
