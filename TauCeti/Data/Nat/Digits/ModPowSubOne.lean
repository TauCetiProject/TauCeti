/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic

/-!
# Words of base-`b` digits modulo `b ^ n - 1`

A word `d : Fin n → Fin b` of base-`b` digits packs to `∑_k d k * b ^ k` (`finFunctionFinEquiv`),
a number in `[0, b ^ n - 1]`. Modulo `b ^ n - 1` the base `b` has order dividing `n`, so exponents
of a character of order `b ^ n - 1` are naturally words read cyclically; this is how exponents of
the fundamental characters of niveau `n` are written in the theory of Serre weights. This file
records how far a word is determined by its value modulo `b ^ n - 1`:

* `finFunctionFinEquiv_rev_comp`: replacing every digit `d k` by `b - 1 - d k` replaces the value
  `v` by `b ^ n - 1 - v`;
* `finFunctionFinEquiv_eq_or_of_modEq`: two words with values congruent modulo `b ^ n - 1` are
  equal, unless one of them is the zero word and the other has every digit equal to `b - 1`.

It also provides the instance `NeZero (b ^ n - 1)` for `1 < b` and `n ≠ 0`, so that
`ZMod (b ^ n - 1)` is finite, the identity `b ^ n = 1` in `ZMod (b ^ n - 1)`, and the factorisation
`(b ^ n - 1) (b ^ n + 1) = b ^ (2 n) - 1` relating the moduli of niveaux `n` and `2 n`.
-/

public section

/-- For a base `b > 1` and a positive length `n`, the modulus `b ^ n - 1` is not zero. -/
instance Nat.neZero_pow_sub_one {b n : ℕ} [Fact (1 < b)] [NeZero n] : NeZero (b ^ n - 1) :=
  ⟨by have := Nat.one_lt_pow (NeZero.ne n) (Fact.out : 1 < b); omega⟩

/-- A base `b` with `b ^ n - 1 ≠ 0` is positive. -/
theorem Nat.pos_of_neZero_pow_sub_one {b n : ℕ} [NeZero (b ^ n - 1)] : 0 < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := NeZero.ne (0 ^ n - 1)
    rcases n with _ | n <;> simp at this
  · exact hb

/-- `(b ^ n - 1) (b ^ n + 1) = b ^ (2 n) - 1`: multiplication by `b ^ n + 1` maps `ZMod (b ^ n - 1)`
into `ZMod (b ^ (2 n) - 1)` (`ZMod.mulCastHom`). -/
theorem Nat.pow_sub_one_mul_pow_add_one (b n : ℕ) :
    (b ^ n - 1) * (b ^ n + 1) = b ^ (2 * n) - 1 := by
  rw [mul_comm, ← mul_self_tsub_one, ← pow_add, two_mul]

/-- In `ZMod (b ^ n - 1)` the base `b` has `b ^ n = 1`. -/
theorem ZMod.natCast_pow_eq_one_of_pos {b : ℕ} (hb : 0 < b) (n : ℕ) :
    (b : ZMod (b ^ n - 1)) ^ n = 1 := by
  have h := ZMod.natCast_self (b ^ n - 1)
  rw [Nat.cast_sub (Nat.one_le_pow n b hb), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h
  exact h

/-- Reversing every digit of a packed word reverses the word: the digits `b - 1 - d k` pack to
`b ^ n - 1 - ∑_k d k * b ^ k`. -/
theorem finFunctionFinEquiv_rev_comp {b n : ℕ} (d : Fin n → Fin b) :
    finFunctionFinEquiv (Fin.rev ∘ d) = (finFunctionFinEquiv d).rev := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases n with _ | n
    · exact Fin.ext (by simp)
    · exact (d 0).elim0
  have hterm (k : Fin n) : (Fin.rev (d k) : ℕ) * b ^ (k : ℕ) + (d k : ℕ) * b ^ (k : ℕ) =
      (b - 1) * b ^ (k : ℕ) := by
    rw [← add_mul, Fin.val_rev]
    have := (d k).isLt
    congr 1
    omega
  have key : (∑ k : Fin n, (Fin.rev (d k) : ℕ) * b ^ (k : ℕ) +
      ∑ k : Fin n, (d k : ℕ) * b ^ (k : ℕ)) + 1 = b ^ n := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun k ↦ b ^ k), mul_comm, geom_sum_mul_of_one_le hb]
    have := Nat.one_le_pow n b hb
    omega
  ext
  rw [Fin.val_rev, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  simp only [Function.comp_apply]
  omega

/-- A packed word of value `0` has every digit `0`. -/
theorem finFunctionFinEquiv_eq_zero_iff {b n : ℕ} {d : Fin n → Fin b} :
    (finFunctionFinEquiv d : ℕ) = 0 ↔ ∀ k, (d k : ℕ) = 0 := by
  rw [finFunctionFinEquiv_apply, Finset.sum_eq_zero_iff]
  refine forall_congr' fun k ↦ ?_
  simp [(d k).pos.ne']

/-- A packed word of value `b ^ n - 1` has every digit `b - 1`. -/
theorem finFunctionFinEquiv_eq_pow_sub_one_iff {b n : ℕ} {d : Fin n → Fin b} :
    (finFunctionFinEquiv d : ℕ) = b ^ n - 1 ↔ ∀ k, (d k : ℕ) = b - 1 := by
  have hrev := congrArg Fin.val (finFunctionFinEquiv_rev_comp d)
  rw [Fin.val_rev] at hrev
  have hlt := (finFunctionFinEquiv d).isLt
  have hiff : (finFunctionFinEquiv d : ℕ) = b ^ n - 1 ↔
      (finFunctionFinEquiv (Fin.rev ∘ d) : ℕ) = 0 := by
    omega
  rw [hiff, finFunctionFinEquiv_eq_zero_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [Function.comp_apply, Fin.val_rev]
  have := (d k).isLt
  omega

/-- **Packed words modulo `b ^ n - 1`.** Two words of length `n` with digits less than `b` whose
values are congruent modulo `b ^ n - 1` are equal, unless one is the zero word and the other has
every digit `b - 1`: the values lie in `[0, b ^ n - 1]`, whose endpoints are the only congruent
pair. -/
theorem finFunctionFinEquiv_eq_or_of_modEq {b n : ℕ} {d e : Fin n → Fin b}
    (h : (finFunctionFinEquiv d : ℕ) ≡ finFunctionFinEquiv e [MOD b ^ n - 1]) :
    d = e ∨ (∀ k, (d k : ℕ) = 0 ∧ (e k : ℕ) = b - 1) ∨
      (∀ k, (d k : ℕ) = b - 1 ∧ (e k : ℕ) = 0) := by
  have hD := Nat.le_sub_one_of_lt (finFunctionFinEquiv d).isLt
  have hE := Nat.le_sub_one_of_lt (finFunctionFinEquiv e).isLt
  unfold Nat.ModEq at h
  rcases hD.lt_or_eq with hd | hd <;> rcases hE.lt_or_eq with he | he
  · rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he] at h
    exact .inl (finFunctionFinEquiv.injective (Fin.ext h))
  · rw [he, Nat.mod_self, Nat.mod_eq_of_lt hd] at h
    exact .inr (.inl fun k ↦
      ⟨finFunctionFinEquiv_eq_zero_iff.1 h k, finFunctionFinEquiv_eq_pow_sub_one_iff.1 he k⟩)
  · rw [hd, Nat.mod_self, Nat.mod_eq_of_lt he] at h
    exact .inr (.inr fun k ↦
      ⟨finFunctionFinEquiv_eq_pow_sub_one_iff.1 hd k, finFunctionFinEquiv_eq_zero_iff.1 h.symm k⟩)
  · exact .inl (finFunctionFinEquiv.injective (Fin.ext (hd.trans he.symm)))
