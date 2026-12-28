/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: `baseChangeOp` is defined from `TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv`, and
-- `Mathlib.LinearAlgebra.TensorProduct.Opposite` carries the algebra structures on the opposite
-- algebras in its type.
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Base change of anti-automorphisms

An anti-automorphism of an `F`-algebra `A` is an `F`-algebra isomorphism `e : A ≃ₐ[F] Aᵐᵒᵖ`. For a
commutative `F`-algebra `R`, it extends to the anti-automorphism `r ⊗ a ↦ r ⊗ e a` of `R ⊗[F] A`
(`AlgEquiv.baseChangeOp`), and more generally so does an anti-isomorphism `e : A ≃ₐ[F] A'ᵐᵒᵖ`.
This is the base change of `e` followed by the comparison
`TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv` of base change with the opposite algebra, which
is the case `e = AlgEquiv.refl`. The extension of an involutive anti-automorphism is involutive
(`AlgEquiv.baseChangeOp_unop_baseChangeOp`). Examples are the base change of the anti-involution of
a cellular algebra and of an algebra with involution.

## Main definitions

* `AlgEquiv.baseChangeOp`: the base change `R ⊗[F] A ≃ₐ[R] (R ⊗[F] A')ᵐᵒᵖ` of an
  anti-isomorphism `e : A ≃ₐ[F] A'ᵐᵒᵖ`.

## Main results

* `AlgEquiv.baseChangeOp_tmul`, `AlgEquiv.baseChangeOp_symm_tmul`: `(r ⊗ a)* = r ⊗ a*`, and the
  inverse on pure tensors.
* `AlgEquiv.baseChangeOp_unop_baseChangeOp` and `AlgEquiv.baseChangeOp_symm_apply`: the base change
  of an involutive anti-automorphism is involutive.
-/

public section

open MulOpposite
open scoped TensorProduct

namespace AlgEquiv

section General

variable {F A A' : Type*} [CommSemiring F] [Semiring A] [Algebra F A] [Semiring A'] [Algebra F A']
  (e : A ≃ₐ[F] A'ᵐᵒᵖ) (R : Type*) [CommSemiring R] [Algebra F R]

/-- The **base change of an anti-isomorphism** `e : A ≃ₐ[F] A'ᵐᵒᵖ` of `F`-algebras along a
commutative `F`-algebra `R`: the anti-isomorphism `r ⊗ a ↦ r ⊗ e a` from `R ⊗[F] A` to
`R ⊗[F] A'`. For `A' = A` this is the base change of an anti-automorphism of `A`. -/
noncomputable def baseChangeOp : R ⊗[F] A ≃ₐ[R] (R ⊗[F] A')ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr AlgEquiv.refl e).trans
    (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv F R A')

/-- The base change of an anti-isomorphism on pure tensors: `(r ⊗ a)* = r ⊗ a*`. -/
@[simp]
theorem baseChangeOp_tmul (r : R) (a : A) :
    e.baseChangeOp R (r ⊗ₜ a) = MulOpposite.op (r ⊗ₜ (e a).unop) := by
  simp [baseChangeOp]

/-- The inverse of the base change of an anti-isomorphism on pure tensors. -/
@[simp]
theorem baseChangeOp_symm_tmul (r : R) (a : A') :
    (e.baseChangeOp R).symm (MulOpposite.op (r ⊗ₜ a)) = r ⊗ₜ e.symm (MulOpposite.op a) := by
  rw [AlgEquiv.symm_apply_eq, baseChangeOp_tmul, apply_symm_apply, unop_op]

end General

variable {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A] {e : A ≃ₐ[F] Aᵐᵒᵖ}
  (R : Type*) [CommSemiring R] [Algebra F R]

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
