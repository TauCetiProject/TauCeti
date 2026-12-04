/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Basic

/-!
# Lexicographic comparison of powers of Lyndon words

Every power of a word smaller than a Lyndon word is still smaller than that Lyndon word.
Consequently, powers of two Lyndon words with the same positive length compare exactly
as their roots do. In particular, extending Lyndon words to a common multiple of their
lengths preserves and reflects strict order. This identifies the increasing order of
Lyndon roots with the increasing order of the corresponding periodic necklaces.

The argument uses the Lyndon suffix comparison, in the form
`List.IsLyndon.append_lt_iff`, from Grinberg–Reiner, *Hopf Algebras in Combinatorics*,
arXiv:1409.8356v7, Proposition 6.1.14.
-/

public section

namespace List

variable {α : Type*} [LinearOrder α] {u v : List α}

/-- Every power of a word smaller than a Lyndon word is smaller than that Lyndon word,
including the zeroth power. -/
theorem IsLyndon.flatten_replicate_lt (hv : v.IsLyndon) (huv : u < v) (m : ℕ) :
    (replicate m u).flatten < v := by
  by_cases hu : u = []
  · simp [hu, nil_lt_iff, hv.ne_nil]
  induction m with
  | zero => simpa using nil_lt_iff.mpr hv.ne_nil
  | succ m ih =>
    rw [replicate_succ, flatten_cons]
    exact (append_left_lt ih).trans ((hv.append_lt_iff hu).mpr huv)

/-- Every power of a word smaller than a Lyndon word is smaller than every positive
power of that Lyndon word. -/
theorem IsLyndon.flatten_replicate_lt_flatten_replicate
    (hv : v.IsLyndon) (huv : u < v) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (replicate m u).flatten < (replicate n v).flatten := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [replicate_succ, flatten_cons]
  exact Lex.append_right (· < ·) _ (hv.flatten_replicate_lt huv m)

/-- Powers of Lyndon words of the same positive length are strictly ordered exactly
when their roots are. The common length is expressed as equality of the products of
the exponents and root lengths. -/
theorem IsLyndon.flatten_replicate_lt_flatten_replicate_iff
    (hu : u.IsLyndon) (hv : v.IsLyndon) {m n : ℕ}
    (hlen : m * u.length = n * v.length) (hm : m ≠ 0) :
    (replicate m u).flatten < (replicate n v).flatten ↔ u < v := by
  have hu₀ := length_pos_iff.mpr hu.ne_nil
  have hn : n ≠ 0 := by
    intro hn
    simp [hn, Nat.mul_eq_zero, hm, hu.ne_nil] at hlen
  constructor
  · intro h
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact huv
    · have hmn : m = n := Nat.eq_of_mul_eq_mul_right hu₀ hlen
      simp [hmn] at h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hlt := hu.flatten_replicate_lt hvu n
      have hle : u ≤ (replicate (k + 1) u).flatten := by
        rw [replicate_succ, flatten_cons]
        exact (prefix_append _ _).le'
      exact (not_lt_of_ge (hlt.trans_le hle).le h).elim
  · exact fun huv ↦ hv.flatten_replicate_lt_flatten_replicate huv m hn

/-- Extending two Lyndon words to a common positive multiple of their lengths preserves
and reflects their lexicographic order. -/
@[simp] theorem IsLyndon.flatten_replicate_div_length_lt_iff
    (hu : u.IsLyndon) (hv : v.IsLyndon) {N : ℕ} (hN : N ≠ 0)
    (huN : u.length ∣ N) (hvN : v.length ∣ N) :
    (replicate (N / u.length) u).flatten <
      (replicate (N / v.length) v).flatten ↔ u < v := by
  apply hu.flatten_replicate_lt_flatten_replicate_iff hv
  · simp only [Nat.div_mul_cancel huN, Nat.div_mul_cancel hvN]
  · intro h
    have hlen := Nat.div_mul_cancel huN
    rw [h, Nat.zero_mul] at hlen
    exact hN hlen.symm

end List
