/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The exceptional pairs of Lawrence and Sawin

The sequence starts at `(1, 5)` and replaces `(a, b)` by `(b, 4 * b + 1 - a)`.
Its terms are precisely the ordered positive solutions to
`a ^ 2 - 4 * a * b + b ^ 2 = a + b`. Replacing the larger entry by the other root
of the same quadratic gives a descent on the smaller entry.
In the exceptional threefold exterior-weight pattern, the two entries give the exterior
exponent and its complement in the dimension of the defining representation.
`exceptionalPair_succ_snd_add_fst` gives the additive form of the recurrence on `ℕ`.

## References

* B. Lawrence and W. Sawin, *The Shafarevich conjecture for hypersurfaces in abelian varieties*,
  Lemma B.7 and the sequence preceding Theorem 3.5.
-/

public section

namespace TauCeti

/-- Consecutive terms of the exceptional Pell sequence, indexed from the pair `(1, 5)`. -/
def exceptionalPair (j : ℕ) : ℕ × ℕ :=
  (fun p : ℕ × ℕ => (p.2, 4 * p.2 + 1 - p.1))^[j] (1, 5)

/-- The sequence starts at the pair of exponents `(1, 5)`. -/
@[simp] theorem exceptionalPair_zero : exceptionalPair 0 = (1, 5) := (rfl)

/-- The next pair shifts the second entry to the first and uses the natural-number
recurrence `4 * b + 1 - a` for the new second entry. -/
theorem exceptionalPair_succ (j : ℕ) : exceptionalPair (j + 1) =
    ((exceptionalPair j).2, 4 * (exceptionalPair j).2 + 1 - (exceptionalPair j).1) := by
  simp only [exceptionalPair, Function.iterate_succ_apply']

/-- The first entry in the next pair is the second entry in the current pair. -/
@[simp] theorem exceptionalPair_succ_fst (j : ℕ) :
    (exceptionalPair (j + 1)).1 = (exceptionalPair j).2 := by
  rw [exceptionalPair_succ]

/-- The first successor of the seed is the pair `(5, 20)`. -/
@[simp] theorem exceptionalPair_one : exceptionalPair 1 = (5, 20) := by
  rw [exceptionalPair_succ, exceptionalPair_zero]
  decide

/-- The second successor of the seed is the pair `(20, 76)`. -/
@[simp] theorem exceptionalPair_two : exceptionalPair 2 = (20, 76) := by
  rw [exceptionalPair_succ, exceptionalPair_one]
  decide

private theorem exceptionalPair_order (j : ℕ) :
    0 < (exceptionalPair j).1 ∧ (exceptionalPair j).1 < (exceptionalPair j).2 := by
  induction j with
  | zero => norm_num [exceptionalPair_zero]
  | succ j ih =>
    rw [exceptionalPair_succ]
    dsimp only
    omega

/-- The first entry of every exceptional pair is positive. -/
theorem exceptionalPair_fst_pos (j : ℕ) : 0 < (exceptionalPair j).1 :=
  (exceptionalPair_order j).1

/-- The entries of every exceptional pair are strictly ordered. -/
theorem exceptionalPair_fst_lt_snd (j : ℕ) : (exceptionalPair j).1 < (exceptionalPair j).2 :=
  (exceptionalPair_order j).2

/-- The second entry of every exceptional pair is positive. -/
theorem exceptionalPair_snd_pos (j : ℕ) : 0 < (exceptionalPair j).2 :=
  (exceptionalPair_fst_pos j).trans (exceptionalPair_fst_lt_snd j)

/-- The next second entry plus the current first entry equals four times the current second
entry plus one. -/
theorem exceptionalPair_succ_snd_add_fst (j : ℕ) :
    (exceptionalPair (j + 1)).2 + (exceptionalPair j).1 = 4 * (exceptionalPair j).2 + 1 := by
  rw [exceptionalPair_succ]
  exact Nat.sub_add_cancel (by have := exceptionalPair_fst_lt_snd j; omega)

/-- The smaller entry increases strictly with the sequence index. -/
theorem exceptionalPair_fst_strictMono : StrictMono fun j => (exceptionalPair j).1 :=
  strictMono_nat_of_lt_succ fun j => by
    simpa only [exceptionalPair_succ_fst] using exceptionalPair_fst_lt_snd j

/-- The larger entry increases strictly with the sequence index. -/
theorem exceptionalPair_snd_strictMono : StrictMono fun j => (exceptionalPair j).2 :=
  strictMono_nat_of_lt_succ fun j => by
    simpa only [exceptionalPair_succ_fst] using exceptionalPair_fst_lt_snd (j + 1)

/-- The quadratic equation preserved by the exceptional-pair recurrence. -/
theorem exceptionalPair_invariant (j : ℕ) :
    ((exceptionalPair j).1 : ℤ) ^ 2 - 4 * (exceptionalPair j).1 * (exceptionalPair j).2 +
      ((exceptionalPair j).2 : ℤ) ^ 2 = (exceptionalPair j).1 + (exceptionalPair j).2 := by
  induction j with
  | zero => norm_num [exceptionalPair_zero]
  | succ j ih =>
    have hle : (exceptionalPair j).1 ≤ 4 * (exceptionalPair j).2 + 1 := by
      have := exceptionalPair_fst_lt_snd j
      omega
    rw [exceptionalPair_succ]
    dsimp only
    push_cast [Nat.cast_sub hle]
    linear_combination ih

private theorem exceptionalPair_descent {a b : ℕ} (ha : 1 < a) (hab : a ≤ b)
    (heq : (a : ℤ) ^ 2 - 4 * a * b + (b : ℤ) ^ 2 = a + b) :
    ∃ c : ℕ, 0 < c ∧ c < a ∧ c + b = 4 * a + 1 ∧
      (c : ℤ) ^ 2 - 4 * c * a + (a : ℤ) ^ 2 = c + a := by
  have hsumSq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 4 * a * b + a + b := by linarith only [heq]
  have hnat : a ^ 2 + b ^ 2 = 4 * a * b + a + b := by exact_mod_cast hsumSq
  have hasq : a * 1 < a * a := Nat.mul_lt_mul_of_pos_left ha (by omega)
  have hb : b < 4 * a + 1 := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul_right b hlarge]
  let c := 4 * a + 1 - b
  have hsum : c + b = 4 * a + 1 := Nat.sub_add_cancel hb.le
  have hprod : b * c + a = a ^ 2 := by nlinarith [congrArg (fun x => x * b) hsum]
  have hca : c < a := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul hab hlarge]
  refine ⟨c, Nat.sub_pos_of_lt hb, hca, hsum, ?_⟩
  have hsumZ : (c : ℤ) + b = 4 * a + 1 := by exact_mod_cast hsum
  rw [eq_sub_of_add_eq hsumZ]
  linear_combination heq

private theorem exists_exceptionalPair {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (heq : (a : ℤ) ^ 2 - 4 * a * b + (b : ℤ) ^ 2 = a + b) :
    ∃ j : ℕ, (a, b) = exceptionalPair j := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases hbase : a = 1
    · subst a
      have hz : (b : ℤ) * (b - 5) = 0 := by linear_combination heq
      have hb : b = 5 := by rcases mul_eq_zero.mp hz with h | h <;> omega
      exact ⟨0, by simp [hb]⟩
    obtain ⟨c, hc, hca, hsum, heq'⟩ := exceptionalPair_descent (by omega : 1 < a) hab heq
    obtain ⟨j, hj⟩ := ih c hca hc hca.le heq'
    refine ⟨j + 1, ?_⟩
    rw [exceptionalPair_succ, ← hj]
    congr 1
    omega

/-- A positive ordered pair satisfies the Pell equation exactly when it occurs at a unique
index of the exceptional sequence. -/
theorem exceptionalPair_classification (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (a : ℤ) ^ 2 - 4 * a * b + (b : ℤ) ^ 2 = a + b ↔
      ∃! j : ℕ, exceptionalPair j = (a, b) := by
  constructor
  · intro heq
    obtain ⟨j, hj⟩ := exists_exceptionalPair ha hab heq
    have hinj : Function.Injective exceptionalPair := fun _ _ h =>
      exceptionalPair_fst_strictMono.injective (congrArg Prod.fst h)
    exact hinj.existsUnique_iff_exists.mpr ⟨j, hj.symm⟩
  · rintro ⟨j, hj, _⟩
    have h := exceptionalPair_invariant j
    rwa [hj] at h

end TauCeti
