/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.GroupTheory.GroupAction.Hom
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Scalar multiplication in finite sums and noncommutative products

Mathlib's `Finset.smul_prod` says that scaling every factor of a product over `s` by `b` scales
the product by `b ^ s.card`. This file proves the same for the product `Finset.noncommProd` of a
family that commutes pairwise on `s`, in a possibly noncommutative monoid.

## Main results

* `TauCeti.map_sum_smul_eq_sum_subtype_ne_zero` restricts a mapped weighted sum to the indices
  whose vectors have nonzero image.
* `Finset.sum_smul_congr_of_ne_zero`: weighted sums need agreement only at nonzero weights;
  zero-weight terms may differ because a zero scalar acts by zero.
* `Finset.smul_noncommProd`: `b ^ s.card • s.noncommProd f _ = s.noncommProd (b • f ·) _`.
-/

public section

open scoped Function

/-- An additive map preserving scalar multiplication sends a weighted sum to the sum
over the indices whose vectors have nonzero image. -/
theorem TauCeti.map_sum_smul_eq_sum_subtype_ne_zero {ι R M N F : Type*} [Fintype ι]
    [AddCommMonoid M] [AddCommMonoid N] [SMul R M] [SMulZeroClass R N]
    [FunLike F M N] [AddMonoidHomClass F M N] [MulActionHomClass F R M N]
    (f : F) (a : ι → R) (p : ι → M) [DecidablePred fun i ↦ f (p i) ≠ 0] :
    f (∑ i, a i • p i) = ∑ i : {i // f (p i) ≠ 0}, a i • f (p i) := by
  simp only [map_sum, map_smul]
  exact (Finset.sum_subtype_eq_sum_of_mem Finset.univ (fun i _ ↦ Finset.mem_univ i)
    (fun i ↦ a i • f (p i)) fun i _ h ↦ by simp [not_ne_iff.mp h]).symm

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
