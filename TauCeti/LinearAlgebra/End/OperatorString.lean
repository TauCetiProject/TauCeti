/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.Group.PowIterate

/-!
# Strings of a pair of operators

Let `G` and `H` be endomorphisms of a module `V`. A *string* of length `N` is a sequence
`v 0, …, v N`, continued by `0`, which `G` moves up and `H` moves down by one step, with
`G (v N) = 0` and `H (v 0) = 0`.

The main examples are Kashiwara's and Lusztig's operators on an integrable module over a quantized
enveloping algebra. Their strings are the sequences `fᵢ^(n) u`, respectively `Fᵢ^(n) u`, for the
weight vectors `u` killed by `Eᵢ`, and every weight vector is a sum `∑ n, w n n` of members of such
strings `w n`. This file shows that an additive subgroup stable under `G` and `H` that contains the
sum contains the first vector `w n 0` of every string `w n` that is zero or has length at least `n`.
For a crystal lattice `L` over a local ring with maximal ideal `𝔪` this is used for the subgroups
`L` and `𝔪 L`.

## Main definitions

* `TauCeti.IsOperatorString G H v N`: `v` is a string of length `N` for `G` and `H`.

## Main results

* `TauCeti.IsOperatorString.pow_left_apply`, `TauCeti.IsOperatorString.pow_left_apply_zero`,
  `TauCeti.IsOperatorString.pow_right_apply_add`, `TauCeti.IsOperatorString.pow_right_apply_self`,
  `TauCeti.IsOperatorString.pow_right_apply_eq_zero`: the powers of `G` and `H` on a string.
* `TauCeti.IsOperatorString.apply_zero_mem_of_sum_mem`: the components of an element of a stable
  subgroup.
* `TauCeti.IsOperatorString.sum_sub_left_right_eq_apply_zero`: `x - G (H x)` is the component of `x`
  killed by `H`.
* `TauCeti.IsOperatorString.pow_right_apply_sum_eq_zero`: a power of `H` kills a sum of members of
  strings.
* `TauCeti.IsOperatorString.pow_left_apply_mem_iff`,
  `TauCeti.IsOperatorString.pow_right_apply_mem_iff`: when the powers of `G` and `H` send a member
  of a string to a given set that contains `0` and is stable under `H`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 16.
-/

public section

open Finset Module

namespace TauCeti

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {G H : End R V}

/-- A **string** of length `N` for two operators `G` and `H`: a sequence `v 0, …, v N`, continued
by `0`, with `G (v n) = v (n + 1)` for `n ≤ N`, `H (v (n + 1)) = v n` for `n < N`, and
`H (v 0) = 0`. -/
structure IsOperatorString (G H : End R V) (v : ℕ → V) (N : ℕ) : Prop where
  left_apply : ∀ n ≤ N, G (v n) = v (n + 1)
  right_apply_succ : ∀ n < N, H (v (n + 1)) = v n
  right_apply_zero : H (v 0) = 0
  eq_zero : ∀ n, N < n → v n = 0

namespace IsOperatorString

variable {v : ℕ → V} {N : ℕ}

/-- The zero sequence is a string of every length. -/
@[simp]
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

/-- `Gᵏ (v n) = v (n + k)` for every `k` and `n`. -/
theorem pow_left_apply (h : IsOperatorString G H v N) (k n : ℕ) : (G ^ k) (v n) = v (n + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, h.left_apply_eq, add_assoc]

/-- `Gⁿ (v 0) = v n`. -/
theorem pow_left_apply_zero (h : IsOperatorString G H v N) (n : ℕ) : (G ^ n) (v 0) = v n := by
  rw [h.pow_left_apply, zero_add]

/-- `Hᵏ (v (k + n)) = v n` for `k + n ≤ N`. -/
theorem pow_right_apply_add (h : IsOperatorString G H v N) {k n : ℕ} (hn : k + n ≤ N) :
    (H ^ k) (v (k + n)) = v n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, add_right_comm, h.right_apply_succ _ (by omega), ih (by omega)]

/-- `Hᵏ (v k) = v 0` for `k ≤ N`. -/
theorem pow_right_apply_self (h : IsOperatorString G H v N) {k : ℕ} (hk : k ≤ N) :
    (H ^ k) (v k) = v 0 := by
  simpa using h.pow_right_apply_add (n := 0) hk

/-- `Hᵏ (v n) = 0` for `n < k`. -/
theorem pow_right_apply_eq_zero (h : IsOperatorString G H v N) {k n : ℕ} (hn : n < k) :
    (H ^ k) (v n) = 0 := by
  rcases le_or_gt n N with hN | hN
  · apply End.pow_map_zero_of_le (Nat.succ_le_of_lt hn)
    rw [pow_succ', mul_apply_eq_comp, h.pow_right_apply_self hN, h.right_apply_zero]
  · rw [h.eq_zero n hN, map_zero]

/-! ### Powers modulo a stable set -/

variable {S : Set V}

/-- Let `S` be a set that contains `0`, is stable under `H`, and does not contain the first vector
of the string `v`. For `n ≤ N`, the vector `Hᵏ (v n)` lies in `S` only when it is zero, that is, for
`n < k`. -/
theorem pow_right_apply_mem_iff (h : IsOperatorString G H v N) (hS : 0 ∈ S)
    (hH : Set.MapsTo H S S) (hv : v 0 ∉ S) {k n : ℕ} (hn : n ≤ N) :
    (H ^ k) (v n) ∈ S ↔ n < k := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · by_contra hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hlt)
    rw [h.pow_right_apply_add hn] at hk
    rw [← h.pow_right_apply_self (k := m) (by omega), pow_apply_eq_iterate] at hv
    exact hv (hH.iterate m hk)
  · rwa [h.pow_right_apply_eq_zero hk]

/-- Let `S` be a set that contains `0`, is stable under `H`, and does not contain the first vector
of the string `v`. The vector `Gᵏ (v n)` lies in `S` only when it is zero, that is, for
`N < n + k`. -/
theorem pow_left_apply_mem_iff (h : IsOperatorString G H v N) (hS : 0 ∈ S)
    (hH : Set.MapsTo H S S) (hv : v 0 ∉ S) {k n : ℕ} : (G ^ k) (v n) ∈ S ↔ N < n + k := by
  rw [h.pow_left_apply]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · by_contra hlt
    rw [← h.pow_right_apply_self (not_lt.mp hlt), pow_apply_eq_iterate] at hv
    exact hv (hH.iterate (n + k) hk)
  · rwa [h.eq_zero _ hk]

/-! ### Sums of members of strings -/

/-- `Hᵐ` kills a sum of the members `w n n` with `n < m` of strings `w n`. -/
theorem pow_right_apply_sum_eq_zero {w : ℕ → ℕ → V} {N : ℕ → ℕ} {m : ℕ}
    (hw : ∀ n < m, IsOperatorString G H (w n) (N n)) : (H ^ m) (∑ n ∈ range m, w n n) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun n hn =>
    (hw n (mem_range.mp hn)).pow_right_apply_eq_zero (mem_range.mp hn)

section AddCommGroup

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] {G H : End R V}
  {w : ℕ → ℕ → V} {N : ℕ → ℕ} {m : ℕ}

/-- **Components of an element of a stable subgroup.** Let `w i` be strings for `G` and `H`, for `i
< m`, and let `S` be an additive subgroup stable under `G` and `H` that contains the sum of the `w i
i` for `i < m`. If `n < m` and the string `w n` has length at least `n` or starts with `0`, then `S`
contains `w n 0`. -/
theorem apply_zero_mem_of_sum_mem {S : AddSubgroup V}
    (hw : ∀ i < m, IsOperatorString G H (w i) (N i)) (hG : ∀ x ∈ S, G x ∈ S)
    (hH : ∀ x ∈ S, H x ∈ S) (hm : ∑ i ∈ range m, w i i ∈ S) {n : ℕ} (hn : n < m)
    (hN : w n 0 ≠ 0 → n ≤ N n) : w n 0 ∈ S := by
  induction m with
  | zero => exact absurd hn n.not_lt_zero
  | succ m ih =>
    rw [sum_range_succ] at hm
    have hwm := hw m m.lt_succ_self
    -- If the last string is long enough, then `H ^ m` sends the sum to its first vector.
    have htop (hmN : m ≤ N m) : w m 0 ∈ S := by
      have h1 : (H ^ m) (∑ i ∈ range m, w i i + w m m) ∈ S := by
        rw [pow_apply_eq_iterate]
        exact Set.MapsTo.iterate (s := (S : Set V)) (fun x hx => hH x hx) m hm
      rwa [map_add, pow_right_apply_sum_eq_zero fun i hi => hw i (by omega), zero_add,
        hwm.pow_right_apply_self hmN] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · refine ih (fun i hi => hw i (by omega)) ?_ hlt
      rcases le_or_gt m (N m) with hmN | hmN
      · have h1 : (G ^ m) (w m 0) ∈ S := by
          rw [pow_apply_eq_iterate]
          exact Set.MapsTo.iterate (s := (S : Set V)) (fun x hx => hG x hx) m (htop hmN)
        rw [hwm.pow_left_apply_zero] at h1
        simpa using sub_mem hm h1
      · rwa [hwm.eq_zero m hmN, add_zero] at hm
    · by_cases h0 : w n 0 = 0
      · exact h0 ▸ zero_mem S
      · exact htop (hN h0)

/-- For a sum `x` of members `w n n` of strings, `x - G (H x)` is the first vector `w 0 0` of the
string for `n = 0`. -/
theorem sum_sub_left_right_eq_apply_zero
    (hw : ∀ n < m + 1, IsOperatorString G H (w n) (N n)) :
    ∑ n ∈ range (m + 1), w n n - G (H (∑ n ∈ range (m + 1), w n n)) = w 0 0 := by
  have hs (n : ℕ) (hn : n ∈ range m) : G (H (w (n + 1) (n + 1))) = w (n + 1) (n + 1) := by
    have h := hw (n + 1) (Nat.succ_lt_succ (mem_range.mp hn))
    by_cases hN : n + 1 ≤ N (n + 1)
    · rw [h.right_apply_succ n (by omega), h.left_apply_eq]
    · rw [h.eq_zero (n + 1) (by omega), map_zero, map_zero]
  simp [sum_range_succ', sum_congr rfl hs, (hw 0 m.succ_pos).right_apply_zero]

end AddCommGroup

end IsOperatorString

end TauCeti
