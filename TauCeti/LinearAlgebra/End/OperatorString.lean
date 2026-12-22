/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Strings of a pair of operators

Let `G` and `H` be endomorphisms of a module `V`. A *string* of length `N` is a sequence
`v 0, …, v N`, continued by `0`, which `G` moves up and `H` moves down by one step, with
`G (v N) = 0` and `H (v 0) = 0`.

The main examples are Kashiwara's and Lusztig's operators on an integrable module over a quantized
enveloping algebra. Their strings are the sequences `fᵢ^(n) u`, respectively `Fᵢ^(n) u`, for the
weight vectors `u` killed by `Eᵢ`, and every weight vector is a sum `∑ n, w n n` of members of such
strings `w n`. This file shows that an additive subgroup stable under `G` and `H` that contains such
a sum contains the first vector `w n 0` of every string. For a crystal lattice `L` over a local ring
with maximal ideal `𝔪` this is used for the subgroups `L` and `𝔪 L`.

## Main definitions

* `TauCeti.IsOperatorString G H v N`: `v` is a string of length `N` for `G` and `H`.

## Main results

* `TauCeti.IsOperatorString.pow_left_apply_zero`, `TauCeti.IsOperatorString.pow_right_apply_add`,
  `TauCeti.IsOperatorString.pow_right_apply_eq_zero`: the powers of `G` and `H` on a string.
* `TauCeti.apply_zero_mem_of_sum_mem`: the components of an element of a stable subgroup.
* `TauCeti.sum_sub_left_right`: `x - G (H x)` is the component of `x` killed by `H`.
* `TauCeti.IsOperatorString.pow_left_apply_mem_iff`,
  `TauCeti.IsOperatorString.pow_right_apply_mem_iff`: the powers of `G` and `H` on a string, modulo
  a stable subgroup.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 16.
-/

public section

open Finset Module

namespace TauCeti

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] {G H : End R V}

/-- A **string** of length `N` for two operators `G` and `H`: a sequence `v 0, …, v N`, continued
by `0`, with `G (v n) = v (n + 1)` for `n ≤ N`, `H (v (n + 1)) = v n` for `n < N`, and
`H (v 0) = 0`. -/
structure IsOperatorString (G H : End R V) (v : ℕ → V) (N : ℕ) : Prop where
  left_apply : ∀ n ≤ N, G (v n) = v (n + 1)
  right_apply_succ : ∀ n < N, H (v (n + 1)) = v n
  right_apply_zero : H (v 0) = 0
  eq_zero : ∀ n, N < n → v n = 0

/-- A subgroup stable under a linear map is stable under its powers. -/
private theorem pow_apply_mem {S : AddSubgroup V} (hG : ∀ x ∈ S, G x ∈ S) (k : ℕ) {x : V}
    (hx : x ∈ S) : (G ^ k) x ∈ S := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hG _ ih

namespace IsOperatorString

variable {v : ℕ → V} {N : ℕ}

/-- The zero sequence is a string of every length. -/
theorem zero (G H : End R V) (N : ℕ) : IsOperatorString G H 0 N where
  left_apply n _ := by simp
  right_apply_succ n _ := by simp
  right_apply_zero := by simp
  eq_zero n _ := by simp

/-- `G (v n) = v (n + 1)` for every `n`. -/
theorem left_apply_eq (h : IsOperatorString G H v N) (n : ℕ) : G (v n) = v (n + 1) := by
  rcases le_or_gt n N with hn | hn
  · exact h.left_apply n hn
  · rw [h.eq_zero n hn, h.eq_zero (n + 1) (by omega), map_zero]

/-- `Gⁿ (v 0) = v n`. -/
theorem pow_left_apply_zero (h : IsOperatorString G H v N) (n : ℕ) : (G ^ n) (v 0) = v n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, h.left_apply_eq]

/-- `Hᵏ (v (k + n)) = v n` for `k + n ≤ N`. -/
theorem pow_right_apply_add (h : IsOperatorString G H v N) {k n : ℕ} (hn : k + n ≤ N) :
    (H ^ k) (v (k + n)) = v n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, add_right_comm, h.right_apply_succ _ (by omega), ih (by omega)]

/-- `Hᵏ (v n) = 0` for `n < k`. -/
theorem pow_right_apply_eq_zero (h : IsOperatorString G H v N) {k n : ℕ} (hn : n < k) :
    (H ^ k) (v n) = 0 := by
  rcases le_or_gt n N with hN | hN
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [show n + m + 1 = m + 1 + n by omega, pow_add, mul_apply_eq_comp]
    have h1 := h.pow_right_apply_add (k := n) (n := 0) hN
    rw [add_zero] at h1
    rw [h1, pow_succ, mul_apply_eq_comp, h.right_apply_zero, map_zero]
  · rw [h.eq_zero n hN, map_zero]

variable {S : AddSubgroup V}

/-- Let `v` be a string whose first vector is not in a subgroup `S` stable under `H`. For `n ≤ N`,
the vector `Hᵏ (v n)` lies in `S` only when it is zero, that is, for `n < k`. -/
theorem pow_right_apply_mem_iff (h : IsOperatorString G H v N) (hH : ∀ x ∈ S, H x ∈ S)
    (hv : v 0 ∉ S) {k n : ℕ} (hn : n ≤ N) : (H ^ k) (v n) ∈ S ↔ n < k := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · by_contra hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hlt)
    rw [h.pow_right_apply_add hn] at hk
    have h1 := h.pow_right_apply_add (k := m) (n := 0) (by omega)
    rw [add_zero] at h1
    exact hv (h1 ▸ pow_apply_mem hH m hk)
  · rw [h.pow_right_apply_eq_zero hk]
    exact zero_mem S

/-- Let `v` be a string whose first vector is not in a subgroup `S` stable under `H`. The vector
`Gᵏ (v n)` lies in `S` only when it is zero, that is, for `N < n + k`. -/
theorem pow_left_apply_mem_iff (h : IsOperatorString G H v N) (hH : ∀ x ∈ S, H x ∈ S)
    (hv : v 0 ∉ S) {k n : ℕ} : (G ^ k) (v n) ∈ S ↔ N < n + k := by
  rw [← h.pow_left_apply_zero n, ← mul_apply_eq_comp, ← pow_add, h.pow_left_apply_zero, add_comm k]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · by_contra hlt
    have h1 := h.pow_right_apply_mem_iff hH hv (k := 0) (not_lt.mp hlt)
    simp [hk] at h1
  · rw [h.eq_zero _ hk]
    exact zero_mem S

end IsOperatorString

/-! ### Sums of members of strings -/

variable {w : ℕ → ℕ → V} {N : ℕ → ℕ} {S : AddSubgroup V}

/-- **Components of an element of a stable subgroup.** Let `w n` be strings for `G` and `H`, of
length at least `n` unless they are zero, and let `S` be an additive subgroup stable under `G` and
`H`. If `S` contains the sum of the `w n n` for `n < m`, then it contains `w n 0` for `n < m`. -/
theorem apply_zero_mem_of_sum_mem (hw : ∀ n, IsOperatorString G H (w n) (N n))
    (hN : ∀ n, w n 0 ≠ 0 → n ≤ N n) (hG : ∀ x ∈ S, G x ∈ S) (hH : ∀ x ∈ S, H x ∈ S) {m : ℕ}
    (hm : ∑ n ∈ range m, w n n ∈ S) {n : ℕ} (hn : n < m) : w n 0 ∈ S := by
  induction m with
  | zero => exact absurd hn n.not_lt_zero
  | succ m ih =>
    rw [sum_range_succ] at hm
    -- The power `H ^ m` of the sum is the first vector of the last string.
    have htop : w m 0 ∈ S := by
      by_cases h0 : w m 0 = 0
      · exact h0 ▸ zero_mem S
      · have h1 := pow_apply_mem hH m hm
        have h2 := (hw m).pow_right_apply_add (k := m) (n := 0) (hN m h0)
        rw [add_zero] at h2
        rwa [map_add, map_sum, sum_eq_zero fun j hj =>
          (hw j).pow_right_apply_eq_zero (mem_range.mp hj), zero_add, h2] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · refine ih ?_ hlt
      rw [← add_sub_cancel_right (∑ j ∈ range m, w j j) (w m m), ← (hw m).pow_left_apply_zero m]
      exact sub_mem ((hw m).pow_left_apply_zero m ▸ hm) (pow_apply_mem hG m htop)
    · exact htop

/-- For a sum `x` of members `w n n` of strings, `x - G (H x)` is the first vector `w 0 0` of the
string for `n = 0`. -/
theorem sum_sub_left_right (hw : ∀ n, IsOperatorString G H (w n) (N n))
    (hN : ∀ n, w n 0 ≠ 0 → n ≤ N n) (m : ℕ) :
    ∑ n ∈ range (m + 1), w n n - G (H (∑ n ∈ range (m + 1), w n n)) = w 0 0 := by
  have hs (n : ℕ) : G (H (w (n + 1) (n + 1))) = w (n + 1) (n + 1) := by
    by_cases h0 : w (n + 1) 0 = 0
    · rw [← (hw (n + 1)).pow_left_apply_zero, h0]
      simp
    · have hn := hN _ h0
      rw [(hw (n + 1)).right_apply_succ n (by omega), (hw (n + 1)).left_apply_eq]
  rw [sum_range_succ', map_add, map_add, (hw 0).right_apply_zero, map_zero, add_zero, map_sum,
    map_sum, sum_congr rfl fun n _ => hs n, add_sub_cancel_left]

/-- Some power of `H` kills a sum of members of strings. -/
theorem pow_right_sum_eq_zero (hw : ∀ n, IsOperatorString G H (w n) (N n)) (m : ℕ) :
    (H ^ m) (∑ n ∈ range m, w n n) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun n hn => (hw n).pow_right_apply_eq_zero (mem_range.mp hn)

end TauCeti
