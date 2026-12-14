/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-!
# Linear equations that are not invariant

A linear equation `a₁x₁ + ⋯ + a_kx_k = c` with integer coefficients is *invariant* when
`a₁ + ⋯ + a_k = 0` and `c = 0`; then every constant tuple `x₁ = ⋯ = x_k` solves it. For an
equation that is not invariant, a single residue class already avoids every solution: with
`s = a₁ + ⋯ + a_k` and `m = |s| + |c| + 1`, the numbers in `{1, …, N}` congruent to `0` modulo `m`
when `c ≠ 0`, or congruent to `1` modulo `m` when `c = 0`, contain no solution at all, and there
are at least `⌊N/m⌋` of them.

The set used here consists of the `⌊N/m⌋` numbers `m j + t` with `j < ⌊N/m⌋`, where `t = m` when
`c ≠ 0` and `t = 1` when `c = 0`. Every variable is then `t` modulo `m`, so a solution would give
`s t ≡ c` modulo `m`; for `t = m` this makes `m` divide `c`, and for `t = 1` and `c = 0` it makes
`m` divide `s`, both impossible since `|s|, |c| < m` and the one in question is nonzero.

## Main declarations

* `TauCeti.exists_forall_sum_mul_ne`: a set of at least `⌊N/m⌋` elements of `{1, …, N}` without
  a solution of a non-invariant equation.
-/

public section

open Finset

namespace TauCeti

/-- The numbers `m j + t` for `j < ⌊N / m⌋`, as integers. -/
private def classSet (m t N : ℕ) : Finset ℤ :=
  (range (N / m)).image fun j : ℕ ↦ ((m * j + t : ℕ) : ℤ)

private theorem classSet_subset {m t N : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) :
    classSet m t N ⊆ Icc (1 : ℤ) N := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
  have hjN : m * (j + 1) ≤ N :=
    (Nat.mul_le_mul_left m (Nat.succ_le_of_lt (mem_range.1 hj))).trans (Nat.mul_div_le N m)
  have hle : m * j + t ≤ N := by
    rw [Nat.mul_succ] at hjN
    omega
  exact mem_Icc.2 ⟨by exact_mod_cast le_add_left ht, by exact_mod_cast hle⟩

private theorem card_classSet (m t N : ℕ) : (classSet m t N).card = N / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [classSet]
  rw [classSet, card_image_of_injective, card_range]
  intro j₁ j₂ h
  have h' : m * j₁ + t = m * j₂ + t := Nat.cast_injective (R := ℤ) h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h')

/-- Every element of `classSet m t N` is `t` modulo `m`. -/
private theorem cast_eq_of_mem_classSet {m t N : ℕ} {x : ℤ} (hx : x ∈ classSet m t N) :
    (x : ZMod m) = t := by
  obtain ⟨j, -, rfl⟩ := mem_image.1 hx
  push_cast
  simp

/-- If every variable lies in `classSet m t N`, a solution of `∑ aᵢ xᵢ = c` gives
`c ≡ (∑ aᵢ) t` modulo `m`. -/
private theorem cast_eq_mul_of_forall_mem {k m t N : ℕ} {a x : Fin k → ℤ} {c : ℤ}
    (hx : ∀ i, x i ∈ classSet m t N) (hsol : ∑ i, a i * x i = c) :
    (c : ZMod m) = ((∑ i, a i : ℤ) : ZMod m) * t := by
  rw [← hsol]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [cast_eq_of_mem_classSet (hx i)]

/-- **Equations that are not invariant.** Let `a₁, …, a_k, c` be integers with
`s = a₁ + ⋯ + a_k ≠ 0` or `c ≠ 0`, and `m = |s| + |c| + 1`. For every `N` there is a set
`A ⊆ {1, …, N}` with at least `⌊N/m⌋` elements on which `a₁x₁ + ⋯ + a_kx_k = c` has no
solution. -/
theorem exists_forall_sum_mul_ne {k : ℕ} (a : Fin k → ℤ) (c : ℤ) (h : ∑ i, a i ≠ 0 ∨ c ≠ 0)
    (N : ℕ) :
    ∃ A ⊆ Icc (1 : ℤ) N, N / ((∑ i, a i).natAbs + c.natAbs + 1) ≤ A.card ∧
      ∀ x : Fin k → ℤ, (∀ i, x i ∈ A) → ∑ i, a i * x i ≠ c := by
  set s := ∑ i, a i
  set m := s.natAbs + c.natAbs + 1
  have hm0 : 0 < m := Nat.succ_pos _
  by_cases hc : c = 0
  · -- Take the class of `1`: a solution would make `m` divide `s ≠ 0`.
    have hs0 : s ≠ 0 := h.resolve_right (not_not.2 hc)
    refine ⟨classSet m 1 N, classSet_subset le_rfl (by omega), (card_classSet m 1 N).ge,
      fun x hx hsol ↦ hs0 ?_⟩
    have h1 := cast_eq_mul_of_forall_mem hx hsol
    rw [hc, Int.cast_zero, Nat.cast_one, mul_one, eq_comm,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by simp only [Int.natAbs_natCast]; omega)
  · -- Take the class of `0`, written as `m`: a solution would make `m` divide `c ≠ 0`.
    refine ⟨classSet m m N, classSet_subset hm0 le_rfl, (card_classSet m m N).ge,
      fun x hx hsol ↦ hc ?_⟩
    have h1 := cast_eq_mul_of_forall_mem hx hsol
    rw [ZMod.natCast_self, mul_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by simp only [Int.natAbs_natCast]; omega)

end TauCeti
