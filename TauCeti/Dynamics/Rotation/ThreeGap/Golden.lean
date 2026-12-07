/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Fib.Zeckendorf
public import TauCeti.Dynamics.Rotation.ThreeGap.ContFract
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio

/-!
# The gaps of the golden rotation

For the golden ratio `φ` every partial quotient is `1`, the convergent denominators are the
Fibonacci numbers `qₖ = Fₖ₊₁` and the absolute errors are `|eₖ| = φ⁻¹ ^ (k + 1)`. For
`Fₖ₊₂ < N ≤ Fₖ₊₃`, that is `qₖ₊₁ < N ≤ qₖ₊₂`, the integer `m = (N - 1 - qₖ) / qₖ₊₁` of
`TauCeti.Rotation.gaps_toFinset_subset_of_convDen_lt` vanishes, because `qₖ₊₂ = qₖ₊₁ + qₖ`, and
the return indices are `Fₖ₊₂` and `Fₖ₊₁`. So the first `N` points of the golden rotation cut the
circle into `N - Fₖ₊₂` gaps `φ⁻¹ ^ (k + 2)`, `N - Fₖ₊₁` gaps `φ⁻¹ ^ (k + 1)` and `Fₖ₊₃ - N` gaps
`φ⁻¹ ^ k = φ⁻¹ ^ (k + 1) + φ⁻¹ ^ (k + 2)`.

Every gap is therefore a power of `φ⁻¹`, and the gaps present at any `N` are among three
consecutive powers. There are exactly two gap lengths when `N ≥ 2` is a Fibonacci number, and
three otherwise. Any two gaps differ by a factor of at most `φ ^ 2`, and the factor `φ ^ 2` is
attained whenever there are three lengths: in this sense the golden rotation is the most even
rhythm.

## Main statements

* `TauCeti.Rotation.gaps_goldenRatio`: for `Fₖ₊₂ < N ≤ Fₖ₊₃`, the multiset of gaps of the first
  `N` points of the golden rotation.
* `TauCeti.Rotation.exists_eq_inv_goldenRatio_pow_of_mem_gaps`: every gap is a power of `φ⁻¹`.
* `TauCeti.Rotation.exists_gaps_goldenRatio_toFinset_subset`: the gaps are among three
  consecutive powers of `φ⁻¹`.
* `TauCeti.Rotation.card_toFinset_gaps_goldenRatio_eq_two_iff`,
  `TauCeti.Rotation.card_toFinset_gaps_goldenRatio_eq_three_iff`: for `N ≥ 2` there are two gap
  lengths exactly when `N` is a Fibonacci number; for every `N` there are three exactly when `N`
  is not a Fibonacci number.
* `TauCeti.Rotation.gaps_goldenRatio_le_sq_mul`: every gap is at most `φ ^ 2` times every other.
* `TauCeti.Rotation.exists_mem_gaps_goldenRatio_eq_sq_mul`: when `N` is not a Fibonacci number,
  some gap is exactly `φ ^ 2` times another.

## References

* V. T. Sós, *On the distribution mod 1 of the sequence nα*, Ann. Univ. Sci. Budapest. Eötvös
  Sect. Math. 1 (1958), 127–134.
* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §3.
-/

public section

open scoped goldenRatio
open Finset Real

namespace TauCeti

namespace Rotation

variable {N k : ℕ}

/-- Every `N ≥ 2` lies in a range `Fₖ₊₂ < N ≤ Fₖ₊₃` between consecutive Fibonacci numbers. -/
private theorem exists_fib_add_two_lt_and_le_fib_add_three (hN : 2 ≤ N) :
    ∃ k, Nat.fib (k + 2) < N ∧ N ≤ Nat.fib (k + 3) := by
  -- `Nat.greatestFib (N - 1) = k + 2` gives `fib (k + 2) ≤ N - 1 < fib (k + 3)`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le'
    (Nat.le_greatestFib.2 (by rw [Nat.fib_two]; omega) : 2 ≤ Nat.greatestFib (N - 1))
  have h₁ := Nat.fib_greatestFib_le (N - 1)
  have h₂ := Nat.lt_fib_greatestFib_add_one (N - 1)
  rw [hk] at h₁ h₂
  exact ⟨k, by omega, by rw [show k + 3 = k + 2 + 1 from rfl]; omega⟩

/-- The three powers of `φ⁻¹` in the gaps for `Fₖ₊₂ < N ≤ Fₖ₊₃` are positive and strictly
decreasing, the largest is the sum of the other two, and it is `φ ^ 2` times the smallest. -/
private theorem inv_goldenRatio_pow_facts (k : ℕ) :
    0 < φ⁻¹ ^ (k + 2) ∧ φ⁻¹ ^ (k + 2) < φ⁻¹ ^ (k + 1) ∧ φ⁻¹ ^ (k + 1) < φ⁻¹ ^ k ∧
      φ⁻¹ ^ (k + 2) + φ⁻¹ ^ (k + 1) = φ⁻¹ ^ k ∧ φ ^ 2 * φ⁻¹ ^ (k + 2) = φ⁻¹ ^ k := by
  have h₀ : 0 < φ⁻¹ := inv_pos.2 goldenRatio_pos
  have h₁ : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
  refine ⟨by positivity, pow_lt_pow_right_of_lt_one₀ h₀ h₁ (by omega),
    pow_lt_pow_right_of_lt_one₀ h₀ h₁ (by omega), ?_, ?_⟩
  · rw [inv_goldenRatio]
    linear_combination (-ψ) ^ k * goldenConj_sq
  · rw [pow_add, ← mul_assoc, mul_comm (φ ^ 2), mul_assoc, ← mul_pow,
      mul_inv_cancel₀ goldenRatio_ne_zero, one_pow, mul_one]

/-- **The gaps of the golden rotation.** For `Fₖ₊₂ < N ≤ Fₖ₊₃`, the points `Int.fract (n * φ)`,
`n < N`, cut the circle into `N - Fₖ₊₂` gaps `φ⁻¹ ^ (k + 2)`, `N - Fₖ₊₁` gaps `φ⁻¹ ^ (k + 1)`
and `Fₖ₊₃ - N` gaps `φ⁻¹ ^ k`. -/
theorem gaps_goldenRatio (hlo : Nat.fib (k + 2) < N) (hup : N ≤ Nat.fib (k + 3)) :
    gaps φ N = Multiset.replicate (N - Nat.fib (k + 2)) (φ⁻¹ ^ (k + 2)) +
      Multiset.replicate (N - Nat.fib (k + 1)) (φ⁻¹ ^ (k + 1)) +
        Multiset.replicate (Nat.fib (k + 3) - N) (φ⁻¹ ^ k) := by
  have hlo' : Real.convDen φ (k + 1) < N := by rwa [Real.convDen_goldenRatio]
  have hup' : N ≤ Real.convDen φ (k + 2) := by rwa [Real.convDen_goldenRatio]
  have hfib : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have hpos : 0 < Nat.fib (k + 2) := Nat.fib_pos.2 (by omega)
  -- The integer `m` vanishes, since `qₖ₊₂ = qₖ₊₁ + qₖ`.
  have hm : (N - 1 - Real.convDen φ k) / Real.convDen φ (k + 1) = 0 := by
    rw [Real.convDen_goldenRatio, Real.convDen_goldenRatio]
    exact Nat.div_eq_of_lt (by rw [show k + 1 + 1 = k + 2 from rfl]; omega)
  have h2 : 2 ≤ #(orbitFract φ N) := by
    rw [card_orbitFract_of_irrational goldenRatio_irrational]
    omega
  have e₀ : |Real.convErr φ k| = φ⁻¹ ^ (k + 1) := by
    rw [Real.abs_convErr_goldenRatio, inv_goldenRatio]
  have e₁ : |Real.convErr φ (k + 1)| = φ⁻¹ ^ (k + 2) := by
    rw [Real.abs_convErr_goldenRatio, inv_goldenRatio]
  have hsum := (inv_goldenRatio_pow_facts k).2.2.2.1
  rw [gaps_eq_replicate_add h2, card_orbitFract_of_irrational goldenRatio_irrational]
  rcases k.even_or_odd with heven | hodd
  · rw [etaPos_eq_abs_convErr_sub_mul_of_even hlo' hup' heven,
      etaNeg_eq_abs_convErr_succ_of_even hlo' hup' heven,
      returnPos_eq_convDen_add_mul_of_even hlo' hup' heven,
      returnNeg_eq_convDen_succ_of_even hlo' hup' heven, hm]
    simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, e₀, e₁, Real.convDen_goldenRatio,
      add_comm (φ⁻¹ ^ (k + 1)), hsum, ← hfib]
    abel
  · rw [etaPos_eq_abs_convErr_succ_of_odd hlo' hup' hodd,
      etaNeg_eq_abs_convErr_sub_mul_of_odd hlo' hup' hodd,
      returnPos_eq_convDen_succ_of_odd hlo' hup' hodd,
      returnNeg_eq_convDen_add_mul_of_odd hlo' hup' hodd, hm]
    simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, e₀, e₁, Real.convDen_goldenRatio,
      hsum, add_comm (Nat.fib (k + 2)), ← hfib]

/-- For `Fₖ₊₂ < N ≤ Fₖ₊₃`, the gap lengths of the golden rotation are `φ⁻¹ ^ (k + 2)` and
`φ⁻¹ ^ (k + 1)`, together with `φ⁻¹ ^ k` unless `N = Fₖ₊₃`. -/
theorem gaps_goldenRatio_toFinset (hlo : Nat.fib (k + 2) < N) (hup : N ≤ Nat.fib (k + 3)) :
    (gaps φ N).toFinset = if N = Nat.fib (k + 3) then {φ⁻¹ ^ (k + 2), φ⁻¹ ^ (k + 1)}
      else {φ⁻¹ ^ (k + 2), φ⁻¹ ^ (k + 1), φ⁻¹ ^ k} := by
  have h₁ : N - Nat.fib (k + 2) ≠ 0 := by omega
  have h₂ : N - Nat.fib (k + 1) ≠ 0 := by
    have := Nat.fib_mono (show k + 1 ≤ k + 2 by omega)
    omega
  ext x
  simp only [gaps_goldenRatio hlo hup, Multiset.mem_toFinset, Multiset.mem_add,
    Multiset.mem_replicate, ne_eq, h₁, h₂, not_false_eq_true, true_and]
  split_ifs with h
  · simp [show Nat.fib (k + 3) - N = 0 by omega]
  · simp [show Nat.fib (k + 3) - N ≠ 0 by omega, or_assoc]

/-- **The gaps of the golden rotation are powers of `φ⁻¹`.** -/
theorem exists_eq_inv_goldenRatio_pow_of_mem_gaps {s : ℝ} (hs : s ∈ gaps φ N) :
    ∃ j : ℕ, s = φ⁻¹ ^ j := by
  rcases lt_or_ge N 2 with hN | hN
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · simp [gaps_zero] at hs
    · rw [gaps_one, Multiset.mem_singleton] at hs
      exact ⟨0, by rw [hs, pow_zero]⟩
  obtain ⟨k, hlo, hup⟩ := exists_fib_add_two_lt_and_le_fib_add_three hN
  rw [gaps_goldenRatio hlo hup] at hs
  simp only [Multiset.mem_add, Multiset.mem_replicate] at hs
  rcases hs with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> exact ⟨_, rfl⟩

/-- **Three consecutive powers.** The gaps of the golden rotation are among three consecutive
powers `φ⁻¹ ^ (k + 2)`, `φ⁻¹ ^ (k + 1)` and `φ⁻¹ ^ k` of `φ⁻¹`. -/
theorem exists_gaps_goldenRatio_toFinset_subset (N : ℕ) :
    ∃ k : ℕ, (gaps φ N).toFinset ⊆ {φ⁻¹ ^ (k + 2), φ⁻¹ ^ (k + 1), φ⁻¹ ^ k} := by
  rcases lt_or_ge N 2 with hN | hN
  · -- At most one point: no gap, or the single gap `1 = φ⁻¹ ^ 0`.
    refine ⟨0, fun x hx => ?_⟩
    obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · simp [gaps_zero] at hx
    · rw [gaps_one, Multiset.toFinset_singleton, Finset.mem_singleton] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, hx, pow_zero, or_true]
  obtain ⟨k, hlo, hup⟩ := exists_fib_add_two_lt_and_le_fib_add_three hN
  refine ⟨k, ?_⟩
  rw [gaps_goldenRatio_toFinset hlo hup]
  split_ifs
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  · exact Finset.Subset.rfl

/-- For `Fₖ₊₂ < N ≤ Fₖ₊₃`, the number of gap lengths of the golden rotation is `2` if `N = Fₖ₊₃`
and `3` otherwise. -/
private theorem card_toFinset_gaps_goldenRatio (hlo : Nat.fib (k + 2) < N)
    (hup : N ≤ Nat.fib (k + 3)) :
    #(gaps φ N).toFinset = if N = Nat.fib (k + 3) then 2 else 3 := by
  obtain ⟨-, h₁, h₂, -, -⟩ := inv_goldenRatio_pow_facts k
  rw [gaps_goldenRatio_toFinset hlo hup]
  split_ifs
  · exact Finset.card_pair h₁.ne
  · rw [Finset.card_insert_of_notMem, Finset.card_pair h₂.ne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h₁.ne, (h₁.trans h₂).ne⟩

/-- For `Fₖ₊₂ < N ≤ Fₖ₊₃`, the integer `N` is a Fibonacci number exactly when `N = Fₖ₊₃`. -/
private theorem exists_fib_eq_iff (hlo : Nat.fib (k + 2) < N) (hup : N ≤ Nat.fib (k + 3)) :
    (∃ j, Nat.fib j = N) ↔ N = Nat.fib (k + 3) := by
  refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨k + 3, h.symm⟩⟩
  subst hj
  have hj : k + 2 < j := (Nat.fib_lt_fib (by omega)).1 hlo
  exact le_antisymm hup (Nat.fib_mono (by omega))

/-- **Two gap lengths at a Fibonacci number.** For `N ≥ 2`, the first `N` points of the golden
rotation cut the circle into gaps of exactly two distinct lengths if and only if `N` is a
Fibonacci number. -/
theorem card_toFinset_gaps_goldenRatio_eq_two_iff (hN : 2 ≤ N) :
    #(gaps φ N).toFinset = 2 ↔ ∃ j, Nat.fib j = N := by
  obtain ⟨k, hlo, hup⟩ := exists_fib_add_two_lt_and_le_fib_add_three hN
  rw [card_toFinset_gaps_goldenRatio hlo hup, exists_fib_eq_iff hlo hup]
  split_ifs with h <;> simp [h]

/-- **Three gap lengths away from the Fibonacci numbers.** The first `N` points of the golden
rotation cut the circle into gaps of exactly three distinct lengths if and only if `N` is not a
Fibonacci number. -/
theorem card_toFinset_gaps_goldenRatio_eq_three_iff :
    #(gaps φ N).toFinset = 3 ↔ ∀ j, Nat.fib j ≠ N := by
  rcases lt_or_ge N 2 with hN | hN
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · exact iff_of_false (by simp [gaps_zero]) fun h => h 0 Nat.fib_zero
    · exact iff_of_false (by simp [gaps_one]) fun h => h 1 Nat.fib_one
  obtain ⟨k, hlo, hup⟩ := exists_fib_add_two_lt_and_le_fib_add_three hN
  rw [card_toFinset_gaps_goldenRatio hlo hup, ← not_exists, exists_fib_eq_iff hlo hup]
  split_ifs with h <;> simp [h]

/-- **The gaps of the golden rotation.** Every gap between the points `Int.fract (n * φ)`,
`n < N`, is at most `φ ^ 2` times every other gap. -/
theorem gaps_goldenRatio_le_sq_mul (N : ℕ) :
    ∀ s ∈ gaps φ N, ∀ t ∈ gaps φ N, s ≤ φ ^ 2 * t := by
  intro s hs t ht
  rcases lt_or_ge N 2 with hN2 | hN2
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · simp [gaps_zero] at hs
    · rw [gaps_one, Multiset.mem_singleton] at hs ht
      subst hs ht
      nlinarith [one_lt_goldenRatio]
  obtain ⟨k, hlo, hup⟩ := exists_fib_add_two_lt_and_le_fib_add_three hN2
  obtain ⟨h₀, h₁, h₂, -, hk⟩ := inv_goldenRatio_pow_facts k
  -- Every gap lies between `φ⁻¹ ^ (k + 2)` and `φ⁻¹ ^ k = φ ^ 2 * φ⁻¹ ^ (k + 2)`.
  rw [gaps_goldenRatio hlo hup] at hs ht
  simp only [Multiset.mem_add, Multiset.mem_replicate] at hs ht
  have hs' : s ≤ φ⁻¹ ^ k := by
    rcases hs with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> linarith
  have ht' : φ⁻¹ ^ (k + 2) ≤ t := by
    rcases ht with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> linarith
  calc s ≤ φ⁻¹ ^ k := hs'
    _ = φ ^ 2 * φ⁻¹ ^ (k + 2) := hk.symm
    _ ≤ φ ^ 2 * t := by gcongr

/-- **The factor `φ ^ 2` is attained.** When `N` is not a Fibonacci number, some gap of the
first `N` points of the golden rotation is exactly `φ ^ 2` times another. -/
theorem exists_mem_gaps_goldenRatio_eq_sq_mul (hfib : ∀ j, Nat.fib j ≠ N) :
    ∃ s ∈ gaps φ N, ∃ t ∈ gaps φ N, s = φ ^ 2 * t := by
  have hN : 2 ≤ N := by
    by_contra h
    obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    exacts [hfib 0 Nat.fib_zero, hfib 1 Nat.fib_one]
  obtain ⟨k, hlo, hup⟩ := exists_fib_add_two_lt_and_le_fib_add_three hN
  have hlt : N < Nat.fib (k + 3) := lt_of_le_of_ne hup (fun h => hfib _ h.symm)
  rw [gaps_goldenRatio hlo hup]
  refine ⟨φ⁻¹ ^ k, Multiset.mem_add.2 (Or.inr (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)),
    φ⁻¹ ^ (k + 2), Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2
      (Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)))), ?_⟩
  exact (inv_goldenRatio_pow_facts k).2.2.2.2.symm

end Rotation

end TauCeti
