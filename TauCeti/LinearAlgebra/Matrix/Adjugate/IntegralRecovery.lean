/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic

/-!
# Integral coordinates from a scaled left inverse

A left inverse up to a cancellable scalar recovers integral coordinates from
linear tests. If the numerator of the inverse has entries in a subsemiring,
it suffices for the test vector to be the scalar times a vector over that
subsemiring. The scalar need not be a unit there.
-/

public section

namespace Matrix

/-- Recover integral coordinates using `B * A = h • 1`. If `A *ᵥ x` is `h` times a vector
with entries in `S` and `B` has entries in `S`, then `x` has entries in `S`. -/
theorem forall_mem_of_mulVec_eq_smul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [CommSemiring R] (B : Matrix n m R) {A : Matrix m n R} {h : R}
    (hBA : B * A = h • 1) (hh : IsLeftRegular h) {S : Subsemiring R} (hB : ∀ i j, B i j ∈ S)
    {x : n → R} {y : m → R} (hxy : A *ᵥ x = h • y) (hy : ∀ j, y j ∈ S) :
    ∀ i, x i ∈ S := by
  have heq := congrArg (fun v ↦ B *ᵥ v) hxy
  rw [mulVec_mulVec, hBA, smul_mulVec, one_mulVec, mulVec_smul] at heq
  intro i
  have hi : x i = (B *ᵥ y) i := hh (congrFun heq i)
  rw [hi, mulVec, dotProduct]
  exact S.sum_mem fun j _ ↦ S.mul_mem (hB i j) (hy j)

end Matrix
