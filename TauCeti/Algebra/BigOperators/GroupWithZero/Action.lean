/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Data.Finset.NoncommProd
import TauCeti.Algebra.BigOperators.Group.Finset.Extend

/-!
# Scalar multiplication in finite sums and noncommutative products

Mathlib's `Finset.smul_prod` says that scaling every factor of a product over `s` by `b` scales
the product by `b ^ s.card`. This file proves the same for the product `Finset.noncommProd` of a
family that commutes pairwise on `s`, in a possibly noncommutative monoid.

## Main results

* `Finset.sum_smul_congr_of_ne_zero`: weighted sums need agreement only at nonzero weights;
  zero-weight terms may differ because a zero scalar acts by zero.
* `Function.Injective.sum_smul_extend_zero`: a weighted sum of an extension by zero is the
  original sum with weights pulled back along the injection.
* `Function.Injective.sum_extend_zero_smul`: a combination whose weights are an extension by zero is
  the original combination of the vectors pulled back along the injection.
* `Finset.smul_noncommProd`: `b ^ s.card • s.noncommProd f _ = s.noncommProd (b • f ·) _`.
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

/-- A weighted sum of an extension by zero is the original sum with the weights pulled back
along the injection. -/
theorem Function.Injective.sum_smul_extend_zero {ι κ R M : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid M] [SMulZeroClass R M] {e : ι → κ} (he : Function.Injective e)
    (g : κ → R) (x : ι → M) :
    ∑ j, g j • Function.extend e x 0 j = ∑ i, g (e i) • x i := by
  symm
  refine Fintype.sum_of_injective e he _ _ (fun j hj ↦ ?_) (fun i ↦ ?_)
  · simp [Function.extend_apply' _ _ _ hj]
  · rw [he.extend_apply]

/-- A combination whose weights are extended by zero along an injection is the original combination
of the vectors pulled back along the injection. -/
theorem Function.Injective.sum_extend_zero_smul {ι κ R M : Type*} [Fintype ι] [Fintype κ]
    [Zero R] [AddCommMonoid M] [SMulWithZero R M] {e : ι → κ} (he : Function.Injective e)
    (x : ι → R) (g : κ → M) :
    ∑ j, Function.extend e x 0 j • g j = ∑ i, x i • g (e i) :=
  he.sum_comp_extend_zero_of_forall_mem (fun _ _ ↦ Finset.mem_univ _) (fun j a ↦ a • g j)
    fun _ ↦ zero_smul R _
