/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Levi ben Gershon's theorem: powers of `2` and `3` differing by `1`

The only pairs of a power of `2` and a power of `3` that differ by `1` are `(2, 1)`, `(2, 3)`,
`(4, 3)` and `(8, 9)`: the solutions `(a, b)` in natural numbers of `|2 ^ a - 3 ^ b| = 1` are
`(1, 0)`, `(1, 1)`, `(2, 1)` and `(3, 2)`. This was proved by Levi ben Gershon in 1343; it is the
case of the bases `2` and `3` of Catalan's equation.

For `2 ^ a + 1 = 3 ^ b`: modulo `4`, an odd `b` forces `a = 1`; for `b = 2 * c` the two factors
of `2 ^ a = (3 ^ c - 1) * (3 ^ c + 1)` are powers of `2` that differ by `2`, so they are `2` and
`4`. For `3 ^ b + 1 = 2 ^ a` with `b ≥ 1`: modulo `3`, `a` is even, `a = 2 * c`, and the two
factors of `3 ^ b = (2 ^ c - 1) * (2 ^ c + 1)` are powers of `3` that differ by `2`, so they are
`1` and `3`.

## Main results

* `TauCeti.two_pow_add_one_eq_three_pow_iff`: `2 ^ a + 1 = 3 ^ b` exactly for
  `(a, b) = (1, 1)` and `(3, 2)`.
* `TauCeti.three_pow_add_one_eq_two_pow_iff`: `3 ^ b + 1 = 2 ^ a` exactly for
  `(a, b) = (1, 0)` and `(2, 1)`.
* `TauCeti.abs_two_pow_sub_three_pow_eq_one_iff`: `|2 ^ a - 3 ^ b| = 1` exactly for
  `(a, b) ∈ {(1, 0), (1, 1), (2, 1), (3, 2)}`.

## References

* S. Simonson, *The Mathematics of Levi ben Gershon, the Ralbag*, pp. 3 and 6–7.
* P. Leonetti, *On consecutive perfect powers with elementary methods*, §1.
-/

public section

namespace TauCeti

/-- Two powers of `2` that differ by `2` are `2` and `4`. -/
theorem two_pow_add_two_eq_two_pow_iff {i j : ℕ} : 2 ^ i + 2 = 2 ^ j ↔ i = 1 ∧ j = 2 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  rcases i with _ | _ | i
  · -- `1 + 2 = 2 ^ j` is odd and greater than `1`.
    rcases j with _ | j
    · norm_num at h
    · rw [pow_zero, pow_succ] at h
      omega
  · exact ⟨rfl, (Nat.pow_right_inj (by norm_num)).1 (by omega : 2 ^ j = 2 ^ 2)⟩
  · -- `4 ∣ 2 ^ (i + 2)`, so `2 ^ j ≡ 2 (mod 4)` and `2 ^ j > 2`.
    have hi := Nat.two_pow_pos i
    rw [pow_succ, pow_succ] at h
    rcases j with _ | _ | j
    · rw [pow_zero] at h
      omega
    · rw [zero_add, pow_one] at h
      omega
    · rw [pow_succ, pow_succ] at h
      omega

/-- Two powers of `3` that differ by `2` are `1` and `3`. -/
theorem three_pow_add_two_eq_three_pow_iff {i j : ℕ} : 3 ^ i + 2 = 3 ^ j ↔ i = 0 ∧ j = 1 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  rcases i with _ | i
  · exact ⟨rfl, (Nat.pow_right_inj (by norm_num)).1 (by omega : 3 ^ j = 3 ^ 1)⟩
  · -- `3 ∣ 3 ^ (i + 1)`, so `3 ^ j ≡ 2 (mod 3)` and `3 ^ j > 1`.
    rw [pow_succ] at h
    rcases j with _ | j
    · rw [pow_zero] at h
      omega
    · rw [pow_succ] at h
      omega

/-- **Levi ben Gershon's theorem, first half.** `2 ^ a + 1 = 3 ^ b` holds exactly for
`(a, b) = (1, 1)` and `(a, b) = (3, 2)`: `2 + 1 = 3` and `8 + 1 = 9`. -/
theorem two_pow_add_one_eq_three_pow_iff {a b : ℕ} :
    2 ^ a + 1 = 3 ^ b ↔ a = 1 ∧ b = 1 ∨ a = 3 ∧ b = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Nat.even_or_odd' b with ⟨c, rfl | rfl⟩
    · -- `b = 2 * c`: the factors `3 ^ c - 1` and `3 ^ c + 1` of `2 ^ a` are powers of `2`.
      have hc : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
      have hsq : 3 ^ c * 3 ^ c = 2 ^ a + 1 := by rw [← pow_add, ← two_mul, ← h]
      have hmul : (3 ^ c + 1) * (3 ^ c - 1) = 2 ^ a := by
        rw [← Nat.mul_self_sub_mul_self_eq, hsq, mul_one, Nat.add_sub_cancel]
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hmul)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
      have hi1 : i = 1 := ((two_pow_add_two_eq_two_pow_iff (i := i) (j := j)).1 (by omega)).1
      subst hi1
      have hc1 : c = 1 := (Nat.pow_right_inj (by norm_num)).1 (by omega : 3 ^ c = 3 ^ 1)
      subst hc1
      rw [mul_one] at h
      exact Or.inr ⟨(Nat.pow_right_inj (by norm_num)).1 (by omega : 2 ^ a = 2 ^ 3), rfl⟩
    · -- `b = 2 * c + 1`: `3 ^ b ≡ 3 (mod 4)`, so `2 ^ a ≡ 2 (mod 4)` and `a = 1`.
      have h4 : 3 ^ (2 * c + 1) % 4 = 3 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      have h2 : 2 ^ a % 4 = 2 := by omega
      have ha : a = 1 := by
        rcases a with _ | _ | a
        · norm_num at h2
        · rfl
        · rw [pow_succ, pow_succ] at h2
          omega
      subst ha
      exact Or.inl ⟨rfl,
        (Nat.pow_right_inj (by norm_num)).1 (by omega : 3 ^ (2 * c + 1) = 3 ^ 1)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Levi ben Gershon's theorem, second half.** `3 ^ b + 1 = 2 ^ a` holds exactly for
`(a, b) = (1, 0)` and `(a, b) = (2, 1)`: `1 + 1 = 2` and `3 + 1 = 4`. -/
theorem three_pow_add_one_eq_two_pow_iff {a b : ℕ} :
    3 ^ b + 1 = 2 ^ a ↔ a = 1 ∧ b = 0 ∨ a = 2 ∧ b = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases b with _ | b
    · exact Or.inl ⟨(Nat.pow_right_inj (by norm_num)).1 (by omega : 2 ^ a = 2 ^ 1), rfl⟩
    rcases Nat.even_or_odd' a with ⟨c, rfl | rfl⟩
    · -- `a = 2 * c`: the factors `2 ^ c - 1` and `2 ^ c + 1` of `3 ^ (b + 1)` are powers of `3`.
      have hc : 1 ≤ 2 ^ c := Nat.one_le_pow _ _ (by norm_num)
      have hsq : 2 ^ c * 2 ^ c = 3 ^ (b + 1) + 1 := by rw [← pow_add, ← two_mul, h]
      have hmul : (2 ^ c + 1) * (2 ^ c - 1) = 3 ^ (b + 1) := by
        rw [← Nat.mul_self_sub_mul_self_eq, hsq, mul_one, Nat.add_sub_cancel]
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro_left _ hmul)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro _ hmul)
      have hi0 : i = 0 :=
        ((three_pow_add_two_eq_three_pow_iff (i := i) (j := j)).1 (by omega)).1
      subst hi0
      have hc1 : c = 1 := (Nat.pow_right_inj (by norm_num)).1 (by omega : 2 ^ c = 2 ^ 1)
      subst hc1
      rw [mul_one] at h
      have hb : b + 1 = 1 :=
        (Nat.pow_right_inj (by norm_num)).1 (by omega : 3 ^ (b + 1) = 3 ^ 1)
      exact Or.inr ⟨rfl, hb⟩
    · -- `a = 2 * c + 1`: `2 ^ a ≡ 2 (mod 3)`, while `3 ^ (b + 1) + 1 ≡ 1 (mod 3)`.
      have h3 : 2 ^ (2 * c + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      rw [pow_succ 3 b] at h
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Levi ben Gershon's theorem.** A power of `2` and a power of `3` differ by `1` exactly in
the four cases `2 - 1`, `3 - 2`, `4 - 3` and `9 - 8`. -/
theorem abs_two_pow_sub_three_pow_eq_one_iff {a b : ℕ} :
    |(2 : ℤ) ^ a - 3 ^ b| = 1 ↔
      (a, b) ∈ ({(1, 0), (1, 1), (2, 1), (3, 2)} : Finset (ℕ × ℕ)) := by
  have h1 : (2 : ℤ) ^ a - 3 ^ b = 1 ↔ 3 ^ b + 1 = 2 ^ a := by
    rw [← Nat.cast_inj (R := ℤ)]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : (2 : ℤ) ^ a - 3 ^ b = -1 ↔ 2 ^ a + 1 = 3 ^ b := by
    rw [← Nat.cast_inj (R := ℤ)]
    push_cast
    constructor <;> intro h <;> linarith
  rw [abs_eq zero_le_one, h1, h2, three_pow_add_one_eq_two_pow_iff,
    two_pow_add_one_eq_three_pow_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

/-! ### Examples -/

/-- `9 - 8 = 1` is the only case with both exponents at least `2`. -/
example {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : |(2 : ℤ) ^ a - 3 ^ b| = 1) :
    a = 3 ∧ b = 2 := by
  rw [abs_two_pow_sub_three_pow_eq_one_iff] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  omega

/-- `2 ^ 3 + 1 = 3 ^ 2`. -/
example : |(2 : ℤ) ^ 3 - 3 ^ 2| = 1 :=
  (abs_two_pow_sub_three_pow_eq_one_iff (a := 3) (b := 2)).2 (by decide)

end TauCeti
