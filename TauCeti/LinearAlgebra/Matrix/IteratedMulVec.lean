/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Iterated multiplication of vectors by rectangular matrices

A succession of matrix kernels may have different index types at different stages. Applying
such kernels to a column vector gives a column vector indexed by the last stage, and commutes
with applying a ring homomorphism to all the entries.
-/

public section

namespace Matrix

variable {R : Type*} [NonAssocSemiring R] {I : ℕ → Type*} [∀ j, Fintype (I j)]

/-- Apply the first `n` rectangular matrices of `A` to `v` in order, starting with `A 0`. -/
def mulVecChain (A : ∀ j, Matrix (I (j + 1)) (I j) R) (v : I 0 → R) :
    (n : ℕ) → I n → R
  | 0 => v
  | n + 1 => A n *ᵥ mulVecChain A v n

/-- The empty chain acts as the identity on its input. -/
@[simp] theorem mulVecChain_zero (A : ∀ j, Matrix (I (j + 1)) (I j) R) (v : I 0 → R) :
    mulVecChain A v 0 = v := (rfl)

/-- Extend the chain by applying the next matrix to the previous output. -/
@[simp] theorem mulVecChain_succ (A : ∀ j, Matrix (I (j + 1)) (I j) R) (v : I 0 → R) (n : ℕ) :
    mulVecChain A v (n + 1) = A n *ᵥ mulVecChain A v n := (rfl)

/-- Entrywise application of a ring homomorphism commutes with the whole chain. -/
theorem map_mulVecChain {S : Type*} [NonAssocSemiring S]
    (A : ∀ j, Matrix (I (j + 1)) (I j) R) (v : I 0 → R) (f : R →+* S) (n : ℕ) :
    f ∘ mulVecChain A v n = mulVecChain (fun j ↦ (A j).map f) (f ∘ v) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [mulVecChain_succ, ← ih]
    ext i
    exact f.map_mulVec (A n) (mulVecChain A v n) i

end Matrix
