/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Natural multiples in scalar extensions

The map `x ↦ 1 ⊗ₜ x` sends natural multiples in a module to multiplication by the
corresponding scalars in its scalar extension.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  {T : Type*} [AddCommMonoid T] [Module R T]

/-- A natural multiple maps to scalar multiplication in the scalar extension. -/
theorem one_tmul_nsmul (k : ℕ) (x : T) :
    (1 : A) ⊗ₜ[R] (k • x) = (k : A) • ((1 : A) ⊗ₜ[R] x) := by
  simpa only [mk_apply, Nat.cast_smul_eq_nsmul] using map_nsmul (mk R A T 1) k x

/-- An equality of natural multiples gives an equality of scalar multiples of their images. -/
theorem natCast_smul_one_tmul_eq_of_nsmul_eq {a b : ℕ} {x y : T} (h : a • x = b • y) :
    (a : A) • ((1 : A) ⊗ₜ[R] x) = (b : A) • ((1 : A) ⊗ₜ[R] y) := by
  rw [← one_tmul_nsmul, ← one_tmul_nsmul, h]

end TensorProduct
