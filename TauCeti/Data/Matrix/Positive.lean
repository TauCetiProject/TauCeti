/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Matrices of natural numbers with positive entries

Adding `1` to every entry is a bijection from the matrices of natural numbers onto those with
positive entries. `Matrix.natCard_and_forall_pos` uses it to count the matrices with positive
entries that satisfy a given condition.

## References

* `Matrix.natCard_and_forall_pos` generalizes the bijection in the proofs of `posMagicCount_eq` and
  `symPosMagicCount_eq` in `EnumerativeCombinatorics/Polyhedral/MagicSquare.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`).
-/

public section

namespace Matrix

/-- **Positive matrices**: adding `1` to every entry is a bijection from the matrices of natural
numbers onto those with positive entries. So the matrices with positive entries that satisfy a
condition `P` are as many as the matrices `A` for which `A` with `1` added to every entry satisfies
`P`. -/
theorem natCard_and_forall_pos {ι κ : Type*} (P : Matrix ι κ ℕ → Prop) :
    Nat.card {A : Matrix ι κ ℕ // P A ∧ ∀ i j, 0 < A i j} =
      Nat.card {A : Matrix ι κ ℕ // P (A + of fun _ _ => 1)} := by
  have hsub {A : Matrix ι κ ℕ} (hA : ∀ i j, 0 < A i j) :
      (of fun i j => A i j - 1) + (of fun _ _ => 1) = A := by
    ext i j
    simpa using Nat.sub_add_cancel (hA i j)
  exact Nat.card_congr
    { toFun A := ⟨of fun i j => A.val i j - 1, by rw [hsub A.property.2]; exact A.property.1⟩
      invFun A := ⟨A.val + of fun _ _ => 1, A.property, by simp⟩
      left_inv A := Subtype.ext (hsub A.property.2)
      right_inv A := by ext; simp }

end Matrix
