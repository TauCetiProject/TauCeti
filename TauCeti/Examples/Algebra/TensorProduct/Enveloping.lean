/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Matrix.Basis
public import TauCeti.Algebra.TensorProduct.Enveloping

/-!
# Examples: bimodules over the enveloping algebra

For `A = Mat₂(k)`, the left action `(a ⊗ op b) m = a m b` and the right action
`m (a ⊗ op b) = b m a` of the enveloping algebra on `A` take different values on
`E₀₁ ⊗ op E₁₀` and `E₁₁`. The quotient `A / [A, A]` is `A` for a commutative algebra, while
`E₀₁` lies in `[A, A]` for `A = Mat₂(k)`.
-/

public section

open MulOpposite Matrix
open scoped TensorProduct
namespace TauCeti

/-- The action `(a ⊗ op b) m = a m b` multiplies in the stated order. -/
example (k : Type*) [CommRing k] :
    let : Module (Matrix (Fin 2) (Fin 2) k ⊗[k] (Matrix (Fin 2) (Fin 2) k)ᵐᵒᵖ)
      (Matrix (Fin 2) (Fin 2) k) := TensorProduct.Algebra.module
    ((single 0 1 1 : Matrix (Fin 2) (Fin 2) k) ⊗ₜ[k] op (single 1 0 1 : Matrix (Fin 2) (Fin 2) k)) •
      (single 1 1 1 : Matrix (Fin 2) (Fin 2) k) = single 0 0 1 := by
  intro
  rw [TensorProduct.Algebra.smul_def]
  simp

/-- The opposite order gives zero: `m (a ⊗ op b) = b m a`. -/
example (k : Type*) [CommRing k] :
    let := envelopingRightModule k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)
    op ((single 0 1 1 : Matrix (Fin 2) (Fin 2) k) ⊗ₜ[k]
      op (single 1 0 1 : Matrix (Fin 2) (Fin 2) k)) •
      (single 1 1 1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
  intro
  rw [envelopingRightModule_op_tmul_smul]
  simp

/-- For a commutative algebra, `[A, A] = 0`. -/
example (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : bimoduleCommutator k A A = ⊥ :=
  (bimoduleCommutator_self k A).trans (commutatorSubmodule_eq_bot k A)

/-- In `Mat₂(k)` the elementary matrix `E₀₁` is a commutator. -/
example (k : Type*) [CommRing k] :
    (single 0 1 1 : Matrix (Fin 2) (Fin 2) k) ∈
      bimoduleCommutator k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k) := by
  rw [bimoduleCommutator_self]
  simpa using mul_sub_mul_mem_commutatorSubmodule k (Matrix (Fin 2) (Fin 2) k)
    (single 0 1 1) (single 1 1 1)

end TauCeti
