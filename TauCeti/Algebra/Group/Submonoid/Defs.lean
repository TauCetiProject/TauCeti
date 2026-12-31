/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Order.Directed

/-!
# Basic facts about submonoid classes

An element outside any `OneMemClass` subset differs from `1`; additively, an element outside any
`ZeroMemClass` subset (such as an additive submonoid, subgroup, ideal, or submodule) is nonzero.

If elements of a submonoid `P` can be moved past `z` to the right, then powers of `z * w` with
`w ∈ P` factor as `z ^ n` times an element of `P`.

## Main results

* `TauCeti.ne_one_of_notMem` and `TauCeti.ne_zero_of_notMem`: `x ∉ s → x ≠ 1` and `x ∉ s → x ≠ 0`.
* `TauCeti.le_of_forall_ne_one` and `TauCeti.le_of_forall_ne_zero` test inclusion on the
  nonidentity or nonzero elements of an ambient subset.
* `TauCeti.exists_mul_pow_eq_pow_mul_of_mem`: if `P * z ⊆ z * P` and `w ∈ P`, then
  `(z * w) ^ n = z ^ n * v` for some `v ∈ P`.
* `TauCeti.directed_dvd_coe`: in a commutative monoid, the elements of a submonoid are directed for
  divisibility.
-/

public section

namespace TauCeti

/-- An element outside a subset containing `1` is not `1`. -/
@[to_additive /-- An element outside a subset containing `0` is nonzero. -/]
theorem ne_one_of_notMem {S M : Type*} [One M] [SetLike S M] [OneMemClass S M] {s : S} {x : M}
    (hx : x ∉ s) : x ≠ 1 :=
  (ne_of_mem_of_not_mem (one_mem s) hx).symm

/-- To prove `H ≤ K` given `H ≤ U`, it suffices to test nonidentity elements of `U`. -/
@[to_additive /-- To prove `H ≤ K` given `H ≤ U`, it suffices to test nonzero elements of `U`. -/]
theorem le_of_forall_ne_one {S M : Type*} [One M] [SetLike S M] [OneMemClass S M]
    [LE S] [IsMemLE S M] {U H K : S} (hle : H ≤ U)
    (h : ∀ u : U, (u : M) ≠ 1 → (u : M) ∈ H → (u : M) ∈ K) : H ≤ K := by
  refine le_iff_mem_imp_mem.mpr fun x hx ↦ ?_
  by_contra hxK
  exact hxK (h ⟨x, mem_of_le_of_mem hle hx⟩ (ne_one_of_notMem hxK) hx)

/-- If every element `a ∈ P` satisfies `a * z = z * b` for some `b ∈ P`, then for every `w ∈ P`
and `n : ℕ`, the power `(z * w) ^ n` equals `z ^ n * v` for some `v ∈ P`. -/
theorem exists_mul_pow_eq_pow_mul_of_mem {M S : Type*} [Monoid M] [SetLike S M]
    [SubmonoidClass S M] {P : S} {z w : M}
    (hz : ∀ a ∈ P, ∃ b ∈ P, a * z = z * b) (hw : w ∈ P) (n : ℕ) :
    ∃ v ∈ P, (z * w) ^ n = z ^ n * v := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, he⟩ := ih
    obtain ⟨b, hb, hf⟩ := hz v hv
    refine ⟨b * w, mul_mem hb hw, ?_⟩
    calc
      (z * w) ^ (n + 1) = z ^ n * (v * z) * w := by rw [pow_succ, he]; simp [mul_assoc]
      _ = z ^ (n + 1) * (b * w) := by rw [hf, pow_succ]; simp [mul_assoc]

/-- In a commutative monoid, the elements of a submonoid form a directed family for divisibility:
any two of them divide their product. -/
theorem directed_dvd_coe {M S : Type*} [CommMonoid M] [SetLike S M] [SubmonoidClass S M]
    (P : S) : Directed (· ∣ ·) ((↑) : P → M) :=
  fun a b ↦ ⟨a * b, dvd_mul_right (a : M) b, dvd_mul_left (b : M) a⟩

end TauCeti

end
