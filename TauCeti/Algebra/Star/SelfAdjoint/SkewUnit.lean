/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.SelfAdjoint.SelfAdjointPartAddHom
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Self-adjoint coordinates along a skew-adjoint unit

Let `E` be a ring with involution and `t` a unit of `E` with `star t = -t`. Let `A` be an `E`-module
with a compatible involution, on which some semiring `S` containing `1 / 2` also acts. Every element
of `A` is `h + t • k` for unique self-adjoint `h` and `k`; for `E = ℂ`, `t = i` and the matrices
over `ℂ` this writes a matrix as `H + i K` with `H` and `K` hermitian. The coordinates of `x` are
the self-adjoint parts of `x` and of `t⁻¹ • x`.

The scalars `S` only supply `1 / 2`. One can take `S = E` if `2` is invertible in `E`, or a subring
of `E` fixed by the involution. The actions of `S` and `E` need not be related.

## Main definitions

* `TauCeti.selfAdjointProdAddEquiv`: the additive equivalence `(h, k) ↦ h + t • k`.

## Main results

* `TauCeti.selfAdjointPartAddHom_add_smul_selfAdjointPartAddHom_inv_smul`: `x = h + t • k` for
  the self-adjoint parts `h` of `x` and `k` of `t⁻¹ • x`.
-/

public section

namespace TauCeti

variable (S : Type*) {E A : Type*} [Semiring S] [Invertible (2 : S)] [Ring E] [StarRing E]
  [AddCommGroup A] [StarAddMonoid A] [Module S A] [Module E A] [StarModule E A] {t : Eˣ}

/-- Splitting off the self-adjoint part with the help of a skew-adjoint unit `t`: every element is
`re x + t • re (t⁻¹ • x)`, where `re` is the self-adjoint part `(x + star x) / 2`. -/
theorem selfAdjointPartAddHom_add_smul_selfAdjointPartAddHom_inv_smul
    (ht : (t : E) ∈ skewAdjoint E) (x : A) :
    (selfAdjointPartAddHom S x : A) +
      (t : E) • (selfAdjointPartAddHom S (((t⁻¹ : Eˣ) : E) • x) : A) = x := by
  have h_inv := skewAdjoint.mem_iff.1 (Units.inv_mem_skewAdjoint ht)
  -- Halving commutes with every additive map, so the two actions need not be assumed to commute.
  have h_half (y : A) : (t : E) • (⅟2 : S) • y = (⅟2 : S) • (t : E) • y := by
    conv_rhs => rw [← invOf_two_smul_add_invOf_two_smul S y, smul_add, smul_add,
      invOf_two_smul_add_invOf_two_smul]
  have h_skew : (t : E) • (((t⁻¹ : Eˣ) : E) • x + star (((t⁻¹ : Eˣ) : E) • x)) = x - star x := by
    simp [star_smul, h_inv, smul_add, ← mul_smul, sub_eq_add_neg]
  rw [selfAdjointPartAddHom_apply_coe, selfAdjointPartAddHom_apply_coe, h_half, h_skew, ← smul_add,
    add_add_sub_cancel, smul_add, invOf_two_smul_add_invOf_two_smul]

/-- **Self-adjoint coordinates along a skew-adjoint unit** `t`: the additive equivalence
`(h, k) ↦ h + t • k` from pairs of self-adjoint elements. -/
def selfAdjointProdAddEquiv (ht : (t : E) ∈ skewAdjoint E) :
    selfAdjoint A × selfAdjoint A ≃+ A :=
  let i : selfAdjoint A →+ A := (selfAdjoint A).subtype
  let f : selfAdjoint A × selfAdjoint A →+ A := i.coprod ((t : E) • i)
  have h_apply (x : selfAdjoint A × selfAdjoint A) : f x = (x.1 : A) + (t : E) • (x.2 : A) := by
    simp [f, i]
  have h_right : Function.RightInverse
      (fun x ↦ (selfAdjointPartAddHom S x, selfAdjointPartAddHom S (((t⁻¹ : Eˣ) : E) • x))) f :=
    fun x ↦ by rw [h_apply, selfAdjointPartAddHom_add_smul_selfAdjointPartAddHom_inv_smul S ht]
  { f with
    invFun x := (selfAdjointPartAddHom S x, selfAdjointPartAddHom S (((t⁻¹ : Eˣ) : E) • x))
    left_inv := h_right.leftInverse_of_injective <| (injective_iff_map_eq_zero f).2 fun x hx ↦ by
      obtain ⟨h₁, h₂⟩ := IsSelfAdjoint.eq_zero_of_add_smul_eq_zero S x.1.property x.2.property ht
        ((h_apply x).symm.trans hx)
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    right_inv := h_right }

/-- The element with self-adjoint coordinates `(h, k)` is `h + t • k`. -/
@[simp]
theorem selfAdjointProdAddEquiv_apply (ht : (t : E) ∈ skewAdjoint E)
    (x : selfAdjoint A × selfAdjoint A) :
    selfAdjointProdAddEquiv S ht x = (x.1 : A) + (t : E) • (x.2 : A) :=
  (rfl)

/-- The self-adjoint coordinates of `x` are the self-adjoint parts of `x` and of `t⁻¹ • x`. -/
@[simp]
theorem selfAdjointProdAddEquiv_symm_apply (ht : (t : E) ∈ skewAdjoint E) (x : A) :
    (selfAdjointProdAddEquiv S ht).symm x =
      (selfAdjointPartAddHom S x, selfAdjointPartAddHom S (((t⁻¹ : Eˣ) : E) • x)) :=
  (rfl)

end TauCeti
