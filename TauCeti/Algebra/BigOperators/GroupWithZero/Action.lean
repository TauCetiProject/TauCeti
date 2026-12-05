/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Scalar multiplication in finite sums and noncommutative products

Mathlib's `Finset.smul_prod` says that scaling every factor of a product over `s` by `b` scales
the product by `b ^ s.card`. This file proves the same for the product `Finset.noncommProd` of a
family that commutes pairwise on `s`, in a possibly noncommutative monoid, and also records a
principal-part reindexing identity for scaled finite sums over `Finset.range`.

## Main results

* `Finset.sum_smul_congr_of_ne_zero`: weighted sums need agreement only at nonzero weights;
  zero-weight terms may differ because a zero scalar acts by zero.
* `Finset.smul_noncommProd`: `b ^ s.card • s.noncommProd f _ = s.noncommProd (b • f ·) _`.
* `TauCeti.pow_inv_sum_range_eq_rev`: reindexing `(x ^ n)⁻¹ • ∑ k ∈ Finset.range n, x ^ k • C k`
  as a reverse-ordered sum over `Fin n` with negative powers `(x ^ (j + 1))⁻¹`.
-/

public section

open scoped Function

namespace Finset

/-- A weighted finite sum is unchanged when its values agree at every nonzero weight.
The weights and values may have different types, and no distributive scalar action is needed. -/
theorem sum_smul_congr_of_ne_zero {ι R A : Type*} [Zero R] [AddCommMonoid A]
    [SMulWithZero R A] (s : Finset ι) (w : ι → R) (f g : ι → A)
    (h : ∀ i ∈ s, w i ≠ 0 → f i = g i) :
    ∑ i ∈ s, w i • f i = ∑ i ∈ s, w i • g i := by
  apply sum_congr rfl
  intro i hi
  by_cases hw : w i = 0
  · simp [hw]
  · rw [h i hi hw]

variable {ι M N : Type*}

/-- Scaling every factor of a noncommutative product over `s` by `b` scales the product by
`b ^ s.card`. -/
theorem smul_noncommProd [Monoid M] [Monoid N] [MulAction M N] [IsScalarTower M N N]
    [SMulCommClass M N N] (s : Finset ι) (b : M) (f : ι → N)
    (comm : (s : Set ι).Pairwise (Commute on f)) :
    b ^ s.card • s.noncommProd f comm =
      s.noncommProd (fun i ↦ b • f i) (comm.mono' fun _ _ h ↦ (h.smul_left b).smul_right b) := by
  induction s using cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [noncommProd_cons, noncommProd_cons, ← ih (comm.mono (by simp)), smul_mul_smul_comm,
      card_cons, pow_succ']

end Finset

namespace TauCeti

/-- Reindex a scaled Taylor polynomial `(x ^ n)⁻¹ • ∑ k ∈ Finset.range n, x ^ k • C k` as a
reverse-ordered sum over `Fin n` with negative powers `(x ^ (j + 1))⁻¹`. -/
theorem pow_inv_sum_range_eq_rev {𝕜 E : Type*} [GroupWithZero 𝕜] [AddCommMonoid E]
    [DistribMulAction 𝕜 E] (x : 𝕜) (n : ℕ) (C : ℕ → E) :
    (x ^ n)⁻¹ • ∑ k ∈ Finset.range n, x ^ k • C k =
      ∑ j : Fin n, (x ^ (j.val + 1))⁻¹ • C (n - 1 - j.val) := by
  by_cases hx : x = 0
  · subst hx
    cases n with
    | zero => simp
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero n), inv_zero, Finset.smul_sum,
        ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (j.rev : ℕ) = n - j.val := by rw [Fin.val_rev]; omega
      simp only [Fin.revPerm_apply, Nat.add_sub_cancel, hj, zero_pow (Nat.succ_ne_zero _),
        inv_zero]
      cases n - j.val <;> simp [smul_smul]
  · rw [Finset.smul_sum]
    have hsum_range :
        ∑ k ∈ Finset.range n, (x ^ n)⁻¹ • x ^ k • C k =
          ∑ k ∈ Finset.range n, (x ^ (n - k))⁻¹ • C k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_range.mp hk).le
      have hxpow : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
      simp [smul_smul, hxpow, hx]
    rw [hsum_range, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.val < n := j.isLt
    simp [Fin.val_rev]
    grind

end TauCeti
