/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Opposite

/-!
# Base change of anti-automorphisms

An anti-automorphism of an `F`-algebra `A` is an `F`-algebra isomorphism `e : A ≃ₐ[F] Aᵐᵒᵖ`. For a
commutative `F`-algebra `R`, it extends to the anti-automorphism `r ⊗ a ↦ r ⊗ e a` of `R ⊗[F] A`
(`AlgEquiv.baseChangeOp`), and the extension of an involutive anti-automorphism is involutive
(`AlgEquiv.baseChangeOp_unop_baseChangeOp`). Examples are the base change of the anti-involution of
a cellular algebra and of an algebra with involution.

## Main definitions

* `AlgEquiv.baseChangeOp`: the base change `R ⊗[F] A ≃ₐ[R] (R ⊗[F] A)ᵐᵒᵖ` of an
  anti-automorphism `e : A ≃ₐ[F] Aᵐᵒᵖ`.

## Main results

* `AlgEquiv.baseChangeOp_tmul`: `(r ⊗ a)* = r ⊗ a*`.
* `AlgEquiv.baseChangeOp_unop_baseChangeOp` and `AlgEquiv.baseChangeOp_symm_apply`: the base change
  of an involutive anti-automorphism is involutive.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace AlgEquiv

variable {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A] (e : A ≃ₐ[F] Aᵐᵒᵖ)
  (R : Type*) [CommSemiring R] [Algebra F R]

/-- The **base change of an anti-automorphism** `e` of an `F`-algebra `A` along a commutative
`F`-algebra `R`: the anti-automorphism `r ⊗ a ↦ r ⊗ e a` of `R ⊗[F] A`. -/
noncomputable def baseChangeOp : R ⊗[F] A ≃ₐ[R] (R ⊗[F] A)ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr (AlgEquiv.toOpposite R R) e).trans
    (Algebra.TensorProduct.opAlgEquiv F R R A)

/-- The base change of an anti-automorphism on pure tensors: `(r ⊗ a)* = r ⊗ a*`. -/
@[simp]
theorem baseChangeOp_tmul (r : R) (a : A) :
    e.baseChangeOp R (r ⊗ₜ a) = MulOpposite.op (r ⊗ₜ (e a).unop) := by
  simp [baseChangeOp]

variable {e}

/-- The base change of an involutive anti-automorphism is involutive: `t** = t`. -/
theorem baseChangeOp_unop_baseChangeOp (he : ∀ a, e (e a).unop = MulOpposite.op a)
    (t : R ⊗[F] A) :
    e.baseChangeOp R (e.baseChangeOp R t).unop = MulOpposite.op t := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simp only [map_add, unop_add, ht, ht', op_add]
  | tmul r a => simp [he]

/-- The inverse of the base change of an involutive anti-automorphism, read in the opposite
algebra, is the base change itself. -/
theorem baseChangeOp_symm_apply (he : ∀ a, e (e a).unop = MulOpposite.op a)
    (t : (R ⊗[F] A)ᵐᵒᵖ) :
    (e.baseChangeOp R).symm t = (e.baseChangeOp R t.unop).unop := by
  rw [AlgEquiv.symm_apply_eq, baseChangeOp_unop_baseChangeOp R he, op_unop]

end AlgEquiv
