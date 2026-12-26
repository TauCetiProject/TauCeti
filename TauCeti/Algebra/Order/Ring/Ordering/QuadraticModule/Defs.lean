/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.SumsOfSquares
import TauCeti.Algebra.Ring.Invertible

/-!
# Quadratic modules of a commutative semiring

A *quadratic module* of a commutative semiring (`TauCeti.IsQuadraticModule`) is a subset containing
`1` that is closed under addition and under `q ↦ a * a * q`. The sums of squares form the smallest
one (`TauCeti.isQuadraticModule_setOf_isSumSq`, `TauCeti.IsQuadraticModule.mem_of_isSumSq`). In a
commutative ring in which `2` is invertible, a quadratic module containing `-1` is the whole ring
(`TauCeti.IsQuadraticModule.eq_univ_of_neg_one_mem`). In particular, so is a subsemiring that
contains the sums of squares and `-1` (`Subsemiring.eq_top_of_neg_one_mem`).

The arguments are adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
files `POLY/Positivity/Representation.lean` and `POLY/Positivity/Archimedean.lean`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Definition 12.1, p. 284.
-/

public section

namespace TauCeti

section CommSemiring

variable {A : Type*} [CommSemiring A]

/-- A *quadratic module* of a commutative semiring `A`: a subset containing `1` that is closed under
addition and under multiplication by squares (Schmüdgen, Definition 12.1). -/
structure IsQuadraticModule (Q : Set A) : Prop where
  one_mem : (1 : A) ∈ Q
  add_mem {a b : A} : a ∈ Q → b ∈ Q → a + b ∈ Q
  mul_self_mul_mem (a : A) {q : A} : q ∈ Q → a * a * q ∈ Q

namespace IsQuadraticModule

variable {Q : Set A} (hQ : IsQuadraticModule Q)
include hQ

/-- A quadratic module contains `0`. -/
theorem zero_mem : (0 : A) ∈ Q := by
  simpa using hQ.mul_self_mul_mem 0 hQ.one_mem

/-- A sum of squares times an element of a quadratic module lies in it. -/
theorem mul_mem_of_isSumSq {s q : A} (hs : IsSumSq s) (hq : q ∈ Q) : s * q ∈ Q := by
  induction hs with
  | zero => simpa using hQ.zero_mem
  | sq_add a _ ih => rw [add_mul]; exact hQ.add_mem (hQ.mul_self_mul_mem a hq) ih

/-- Every sum of squares lies in a quadratic module. -/
theorem mem_of_isSumSq {s : A} (hs : IsSumSq s) : s ∈ Q := by
  simpa using hQ.mul_mem_of_isSumSq hs hQ.one_mem

end IsQuadraticModule

/-- The sums of squares of `A` form a quadratic module, the smallest one by
`TauCeti.IsQuadraticModule.mem_of_isSumSq`. -/
theorem isQuadraticModule_setOf_isSumSq : IsQuadraticModule {a : A | IsSumSq a} where
  one_mem := IsSumSq.one
  add_mem := IsSumSq.add
  mul_self_mul_mem a _ hq := (IsSumSq.mul_self a).mul hq

end CommSemiring

/-- In a commutative ring in which `2` is invertible, a quadratic module containing `-1` is the
whole ring, since `a = ((a + 1) / 2) ^ 2 - ((a - 1) / 2) ^ 2` for every `a`. -/
theorem IsQuadraticModule.eq_univ_of_neg_one_mem {A : Type*} [CommRing A] {Q : Set A}
    (hQ : IsQuadraticModule Q) (h2 : IsUnit (2 : A)) (h : -1 ∈ Q) : Q = Set.univ := by
  let := h2.invertible
  refine Set.eq_univ_of_forall fun a ↦ ?_
  obtain ⟨x, y, rfl⟩ := IsSquare.exists_eq_sq_sub_mul_sq IsSquare.one isUnit_one a
  simpa only [mul_one, mul_neg_one, one_mul, sq, sub_eq_add_neg] using
    hQ.add_mem (hQ.mul_self_mul_mem x hQ.one_mem) (hQ.mul_self_mul_mem y h)

/-- In a commutative ring in which `2` is invertible, a subsemiring `T` that contains the sums of
squares and `-1` is the whole ring. In `ℤ[i]`, where `2` is not invertible, the sums of squares
contain `-1 = i ^ 2` and not `i`. -/
theorem _root_.Subsemiring.eq_top_of_neg_one_mem {R : Type*} [CommRing R] (T : Subsemiring R)
    (hT : Subsemiring.sumSq R ≤ T) (h2 : IsUnit (2 : R)) (h : -1 ∈ T) : T = ⊤ := by
  have hQ : IsQuadraticModule (T : Set R) :=
    ⟨T.one_mem, T.add_mem, fun a _ ↦ T.mul_mem (hT (Subsemiring.mem_sumSq.2 (.mul_self a)))⟩
  rw [← SetLike.coe_set_eq, hQ.eq_univ_of_neg_one_mem h2 (SetLike.mem_coe.2 h),
    Subsemiring.coe_top]

end TauCeti
