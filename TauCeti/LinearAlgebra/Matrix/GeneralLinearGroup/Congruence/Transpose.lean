/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- Non-public: the transpose lemmas are used only in proofs.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# Transposition on a principal congruence subgroup

Let `A` be a commutative ring and `I` an ideal of `A`, and write `GL_m(A, I)` for the group of
invertible matrices congruent to the identity modulo `I`, the kernel of reduction modulo `I`.
Transposition commutes with reduction modulo `I`
(`Matrix.GeneralLinearGroup.unop_transposeMulEquiv_mem_ker_map_iff`), so it restricts to an
anti-automorphism of `GL_m(A, I)`, which is an involution.

For a homomorphism `κ : GL_m(A, I) →* C` to a group whose kernel is stable under this
transposition, `MonoidHom.rangeOpMulEquiv` applied to it gives the anti-automorphism
`κ x ↦ κ xᵀ` of the range of `κ`, which Bass, Milnor and Serre use in their extension argument for
Mennicke symbols.

## Main definitions

* `Ideal.transposeMulEquiv I m`: transposition, as an anti-automorphism of `GL_m(A, I)`.

## Main results

* `Ideal.coe_unop_transposeMulEquiv`: the matrix underlying the transpose of `x ∈ GL_m(A, I)` is
  the transpose of `x`.
* `Ideal.unop_transposeMulEquiv_unop_transposeMulEquiv`, `Ideal.transposeMulEquiv_symm_apply_op`:
  transposition on `GL_m(A, I)` is an involution.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §9.
-/

public section

open Matrix MulOpposite

variable {A : Type*} [CommRing A]

namespace Ideal

variable (I : Ideal A) (m : Type*) [Fintype m] [DecidableEq m]

/-- Transposition, as an anti-automorphism of the group `GL_m(A, I)` of invertible matrices
congruent to the identity modulo `I`. -/
def transposeMulEquiv :
    (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker ≃*
      ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker)ᵐᵒᵖ where
  toFun x := op ⟨(GeneralLinearGroup.transposeMulEquiv m x).unop,
    (GeneralLinearGroup.unop_transposeMulEquiv_mem_ker_map_iff _ _).2 x.property⟩
  invFun x := ⟨(GeneralLinearGroup.transposeMulEquiv m x.unop).unop,
    (GeneralLinearGroup.unop_transposeMulEquiv_mem_ker_map_iff _ _).2 x.unop.property⟩
  left_inv x := Subtype.ext <| by simp
  right_inv x := unop_injective <| Subtype.ext <| by simp
  map_mul' x y := unop_injective <| Subtype.ext <| by simp

variable {I m}

/-- The matrix underlying the transpose of `x ∈ GL_m(A, I)` is the transpose of `x`. -/
@[simp]
theorem coe_unop_transposeMulEquiv
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) :
    ((I.transposeMulEquiv m x).unop : GL m A) =
      (GeneralLinearGroup.transposeMulEquiv m (x : GL m A)).unop :=
  (rfl)

/-- Transposing twice gives back the matrix. -/
@[simp]
theorem unop_transposeMulEquiv_unop_transposeMulEquiv
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) :
    (I.transposeMulEquiv m (I.transposeMulEquiv m x).unop).unop = x :=
  Subtype.ext <| by simp

/-- Transposition on `GL_m(A, I)` is its own inverse. -/
@[simp]
theorem transposeMulEquiv_symm_apply_op
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) :
    (I.transposeMulEquiv m).symm (op x) = (I.transposeMulEquiv m x).unop :=
  (rfl)

end Ideal
