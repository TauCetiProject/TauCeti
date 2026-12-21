/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.SelfAdjoint.HermitianPart
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Self-adjoint coordinates along a skew-adjoint unit

Let `R` be a ring with involution in which `2` is invertible, with a unit `t` such that
`star t = -t`, and let `A` be an `R`-module with a compatible involution. Every element of `A` is
`h + t • k` for unique self-adjoint `h` and `k`; for `ℂ`, `t = i` and the matrices over `ℂ` this
writes a matrix as `H + i K` with `H` and `K` hermitian. The coordinates of `x` are the hermitian
parts of `x` and of `t⁻¹ • x`.

When the involution of `R` is described by a fixed subring `F` in which `2` is invertible,
`TauCeti.selfAdjointPart_add_smul_selfAdjointPart_inv_smul` is the decomposition in terms of `F`.

## Main definitions

* `TauCeti.selfAdjointProdAddEquiv`: the additive equivalence `(h, k) ↦ h + t • k`.
-/

public section

namespace TauCeti

variable (R : Type*) {A : Type*} [Ring R] [StarRing R] [Invertible (2 : R)] [AddCommGroup A]
  [StarAddMonoid A] [Module R A] [StarModule R A] {t : Rˣ}

/-- **Self-adjoint coordinates along a skew-adjoint unit** `t`: the additive equivalence
`(h, k) ↦ h + t • k` from pairs of self-adjoint elements. -/
def selfAdjointProdAddEquiv (ht : (t : R) ∈ skewAdjoint R) :
    selfAdjoint A × selfAdjoint A ≃+ A :=
  let f : selfAdjoint A × selfAdjoint A →+ A :=
    { toFun x := (x.1 : A) + (t : R) • (x.2 : A)
      map_zero' := by simp
      map_add' x y := by
        simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, smul_add]
        rw [add_add_add_comm] }
  have h_right : Function.RightInverse
      (fun x ↦ (hermitianPart R x, hermitianPart R (((t⁻¹ : Rˣ) : R) • x))) f := fun x ↦ by
    have h_inv := skewAdjoint.mem_iff.1 (Units.inv_mem_skewAdjoint ht)
    have h_comm : (t : R) * ⅟2 = ⅟2 * t := ((Commute.ofNat_right (t : R) 2).invOf_right).eq
    have h_skew : (t : R) • (⅟2 : R) • (((t⁻¹ : Rˣ) : R) • x + star (((t⁻¹ : Rˣ) : R) • x)) =
        (⅟2 : R) • (x - star x) := by
      rw [star_smul, h_inv, ← mul_smul, h_comm, mul_smul, smul_add, ← mul_smul, ← mul_smul, mul_neg,
        Units.mul_inv, neg_smul, one_smul, one_smul, sub_eq_add_neg]
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coe_hermitianPart]
    rw [h_skew, ← smul_add, add_add_sub_cancel, smul_add, invOf_two_smul_add_invOf_two_smul]
  { f with
    invFun x := (hermitianPart R x, hermitianPart R (((t⁻¹ : Rˣ) : R) • x))
    left_inv := h_right.leftInverse_of_injective <| (injective_iff_map_eq_zero f).2 fun x hx ↦ by
      obtain ⟨h₁, h₂⟩ := IsSelfAdjoint.eq_zero_of_add_smul_eq_zero R x.1.property x.2.property ht hx
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    right_inv := h_right }

/-- The element with self-adjoint coordinates `(h, k)` is `h + t • k`. -/
@[simp]
theorem selfAdjointProdAddEquiv_apply (ht : (t : R) ∈ skewAdjoint R)
    (x : selfAdjoint A × selfAdjoint A) :
    selfAdjointProdAddEquiv R ht x = (x.1 : A) + (t : R) • (x.2 : A) :=
  (rfl)

/-- The self-adjoint coordinates of `x` are the hermitian parts of `x` and of `t⁻¹ • x`. -/
@[simp]
theorem selfAdjointProdAddEquiv_symm_apply (ht : (t : R) ∈ skewAdjoint R) (x : A) :
    (selfAdjointProdAddEquiv R ht).symm x =
      (hermitianPart R x, hermitianPart R (((t⁻¹ : Rˣ) : R) • x)) :=
  (rfl)

end TauCeti
