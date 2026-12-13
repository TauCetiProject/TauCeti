/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- Non-public: `RingHom.map_unop_transposeMulEquiv` and
-- `Matrix.GeneralLinearGroup.transposeMulEquiv_transposeMulEquiv` are used only in proofs.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# Transposition on a principal congruence subgroup

Let `A` be a commutative ring and `I` an ideal of `A`, and write `GL_m(A, I)` for the group of
invertible matrices congruent to the identity modulo `I`. Transposition commutes with reduction
modulo `I`, so the transpose of an invertible matrix lies in `GL_m(A, I)` exactly when the matrix
does (`Ideal.unop_transposeMulEquiv_mem_ker_map_quotientMk_iff`). Transposition is therefore an
anti-automorphism of `GL_m(A, I)` (`Ideal.transposeMulEquiv`).

Let `κ : GL_m(A, I) → C` be a monoid homomorphism whose kernel is stable under transposition. Then
`κ x ↦ κ xᵀ` is well defined on the image of `κ` and reverses products: it is an isomorphism from
the image onto its opposite, equal to its own inverse (`Ideal.transposeMrangeEquiv`). It is defined
on the image of `κ` only.

## Main definitions

* `Ideal.transposeMulEquiv I m`: transposition on `GL_m(A, I)`.
* `Ideal.transposeMrangeEquiv I κ htr`: the transpose on the image of `κ`.

## Main results

* `Ideal.unop_transposeMulEquiv_mem_ker_map_quotientMk_iff`: the transpose of `g` is congruent to
  the identity modulo `I` exactly when `g` is.
* `Ideal.coe_unop_transposeMrangeEquiv_mk`: the transpose on the image sends `κ x` to `κ xᵀ`;
  `Ideal.unop_transposeMrangeEquiv_unop_transposeMrangeEquiv`: it is an involution.
-/

public section

open Matrix MulOpposite

variable {A : Type*} [CommRing A]

namespace Ideal

variable (I : Ideal A)

/-- The transpose of `g` is congruent to the identity modulo `I` exactly when `g` is. -/
theorem unop_transposeMulEquiv_mem_ker_map_quotientMk_iff {m : Type*} [Fintype m] [DecidableEq m]
    (g : GL m A) :
    (GeneralLinearGroup.transposeMulEquiv m g).unop ∈
        (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker ↔
      g ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker := by
  simp only [MonoidHom.mem_ker, RingHom.map_unop_transposeMulEquiv]
  rw [MulOpposite.unop_eq_one_iff, MulEquiv.map_eq_one_iff]

/-! ## Transposition on `GL_m(A, I)` -/

section Transpose

variable (m : Type*) [Fintype m] [DecidableEq m]

/-- Transposition, as an anti-automorphism of the group `GL_m(A, I)` of invertible matrices
congruent to the identity modulo `I`. -/
def transposeMulEquiv :
    (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker ≃*
      ((GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker)ᵐᵒᵖ where
  toFun x := op ⟨(GeneralLinearGroup.transposeMulEquiv m x).unop,
    (unop_transposeMulEquiv_mem_ker_map_quotientMk_iff I _).2 x.property⟩
  invFun x := ⟨(GeneralLinearGroup.transposeMulEquiv m x.unop).unop,
    (unop_transposeMulEquiv_mem_ker_map_quotientMk_iff I _).2 x.unop.property⟩
  left_inv x := Subtype.ext <| Units.ext <| by simp
  right_inv x := unop_injective <| Subtype.ext <| Units.ext <| by simp
  map_mul' x y := unop_injective <| Subtype.ext <| Units.ext <| by simp

variable {m}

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
  Subtype.ext <| Units.ext <| by simp

end Transpose

/-! ## The transpose on the image of `κ` -/

section Image

variable {m : Type*} [Fintype m] [DecidableEq m] {C : Type*} [MulOneClass C]
  (κ : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker →* C)
  (htr : ∀ x, κ x = 1 → κ (I.transposeMulEquiv m x).unop = 1)

include htr in
/-- If the kernel of `κ` is stable under transposition, the value of `κ` at the transpose of `x`
depends only on `κ x`. -/
theorem map_unop_transposeMulEquiv_eq_of_map_eq
    {x y : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker} (h : κ x = κ y) :
    κ (I.transposeMulEquiv m x).unop = κ (I.transposeMulEquiv m y).unop := by
  have h₁ : κ (x * y⁻¹) = 1 := by rw [map_mul, h, ← map_mul, mul_inv_cancel, map_one]
  have h₂ : κ ((I.transposeMulEquiv m y).unop⁻¹ * (I.transposeMulEquiv m x).unop) = 1 := by
    simpa only [map_mul, map_inv, unop_mul, unop_inv] using htr _ h₁
  calc κ (I.transposeMulEquiv m x).unop
      = κ ((I.transposeMulEquiv m y).unop *
          ((I.transposeMulEquiv m y).unop⁻¹ * (I.transposeMulEquiv m x).unop)) := by
        rw [mul_inv_cancel_left]
    _ = κ (I.transposeMulEquiv m y).unop := by rw [map_mul, h₂, mul_one]

/-- The transpose of a preimage of `c` under `κ`, chosen once for all. -/
private noncomputable def transposeMrangeAux (c : MonoidHom.mrange κ) :
    MonoidHom.mrange κ :=
  ⟨κ (I.transposeMulEquiv m (MonoidHom.mem_mrange.1 c.property).choose).unop, _, rfl⟩

include htr in
private theorem coe_transposeMrangeAux
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) (c : MonoidHom.mrange κ)
    (hx : κ x = c) : (transposeMrangeAux I κ c : C) = κ (I.transposeMulEquiv m x).unop :=
  map_unop_transposeMulEquiv_eq_of_map_eq I κ htr
    ((MonoidHom.mem_mrange.1 c.property).choose_spec.trans hx.symm)

include htr in
/-- The transpose on the image of `κ` is an involution, whatever preimages it chooses. -/
private theorem transposeMrangeAux_involutive : Function.Involutive (transposeMrangeAux I κ) := by
  intro c
  obtain ⟨x, hx⟩ := MonoidHom.mem_mrange.1 c.property
  refine Subtype.ext ?_
  rw [coe_transposeMrangeAux I κ htr (I.transposeMulEquiv m x).unop _
    (coe_transposeMrangeAux I κ htr x c hx).symm, unop_transposeMulEquiv_unop_transposeMulEquiv,
    hx]

/-- **The transpose on the image of `κ`**: when the kernel of `κ` is stable under transposition,
`κ x ↦ κ xᵀ` is a well-defined map on the image of `κ`
(`Ideal.coe_unop_transposeMrangeEquiv_mk`). It reverses products, so it is an isomorphism onto
the opposite of the image, and it is its own inverse
(`Ideal.unop_transposeMrangeEquiv_unop_transposeMrangeEquiv`). It is defined on the image of `κ`
only. -/
noncomputable def transposeMrangeEquiv :
    MonoidHom.mrange κ ≃* (MonoidHom.mrange κ)ᵐᵒᵖ where
  toFun c := op (transposeMrangeAux I κ c)
  invFun c := transposeMrangeAux I κ c.unop
  left_inv := transposeMrangeAux_involutive I κ htr
  right_inv c := unop_injective (transposeMrangeAux_involutive I κ htr c.unop)
  map_mul' c d := by
    obtain ⟨x, hx⟩ := MonoidHom.mem_mrange.1 c.property
    obtain ⟨y, hy⟩ := MonoidHom.mem_mrange.1 d.property
    refine unop_injective (Subtype.ext ?_)
    rw [unop_op, unop_mul, unop_op, unop_op, Submonoid.coe_mul,
      coe_transposeMrangeAux I κ htr (x * y) _ (by rw [map_mul, hx, hy, Submonoid.coe_mul]),
      coe_transposeMrangeAux I κ htr x c hx, coe_transposeMrangeAux I κ htr y d hy, map_mul,
      unop_mul, map_mul]

/-- The transpose on the image of `κ` sends `κ x` to `κ xᵀ`. -/
theorem coe_unop_transposeMrangeEquiv_mk
    (x : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker) :
    ((I.transposeMrangeEquiv κ htr ⟨κ x, x, rfl⟩).unop : C) =
      κ (I.transposeMulEquiv m x).unop :=
  coe_transposeMrangeAux I κ htr x _ rfl

/-- The transpose on the image of `κ` is its own inverse. -/
theorem transposeMrangeEquiv_symm_apply_op (c : MonoidHom.mrange κ) :
    (I.transposeMrangeEquiv κ htr).symm (op c) = (I.transposeMrangeEquiv κ htr c).unop :=
  (rfl)

/-- Applying the transpose on the image of `κ` twice gives back the element. -/
@[simp]
theorem unop_transposeMrangeEquiv_unop_transposeMrangeEquiv (c : MonoidHom.mrange κ) :
    (I.transposeMrangeEquiv κ htr (I.transposeMrangeEquiv κ htr c).unop).unop = c := by
  rw [← transposeMrangeEquiv_symm_apply_op, op_unop, MulEquiv.symm_apply_apply]

end Image

end Ideal
