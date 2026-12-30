/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.Algebra.CrossedProduct.Basic
import TauCeti.Algebra.Algebra.Opposite

/-!
# The opposite of a crossed product

Let `L` be a commutative `K`-algebra and `c` a `2`-cocycle of `Aut_K(L)` with values in `Lˣ`. The
opposite of the crossed product of `c` is the crossed product of the inverse cocycle `c⁻¹`. The
isomorphism is the identity on `L` and sends `u_σ` to `u_σ⁻¹`: in the opposite algebra the relation
`x u_σ⁻¹ = u_σ⁻¹ σ(x)` reads `u_σ⁻¹ * x = σ(x) * u_σ⁻¹`, and the product of `u_σ⁻¹` and `u_τ⁻¹` is
`(u_σ u_τ)⁻¹ = u_(σ τ)⁻¹ c(σ, τ)⁻¹`. The group `Aut_K(L)` can be infinite.

## Main definitions

* `TauCeti.CrossedProduct.opEquiv`: the isomorphism of the crossed product of `c'` with the opposite
  of the crossed product of `c`, for `c * c' = 1`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §4.4.
-/

public section

noncomputable section

namespace TauCeti.CrossedProduct

variable {K L : Type*} [CommSemiring K] [CommRing L] [Algebra K L] {c c' : TwoCocycle K L}

/-- The homomorphism underlying `opEquiv`. -/
private def opHom (h : c * c' = 1) : CrossedProduct c' →ₐ[K] (CrossedProduct c)ᵐᵒᵖ :=
  have hc (σ τ : L ≃ₐ[K] L) : c'.toFun σ τ = (c.toFun σ τ)⁻¹ := by
    rw [eq_inv_of_mul_eq_one_right h, TwoCocycle.toFun_inv]
  lift ⟨((inc c).toOppositeOfComm, fun σ ↦ .op ↑(isUnit_basis c σ).unit⁻¹),
    fun σ x ↦ by
      -- In the crossed product this is `x u_σ⁻¹ = u_σ⁻¹ σ(x)`.
      have hx : SemiconjBy ((isUnit_basis c σ).unit : CrossedProduct c) (inc c x) (inc c (σ x)) :=
        basis_mul_inc σ x
      simpa [← MulOpposite.op_mul] using hx.units_inv_symm_left.eq.symm,
    fun σ τ ↦ by
      -- In the crossed product this is `u_τ⁻¹ u_σ⁻¹ = u_(σ τ)⁻¹ c(σ, τ)⁻¹`.
      have hu : (isUnit_basis c σ).unit * (isUnit_basis c τ).unit =
          Units.map (inc c).toMonoidHom (c.toFun σ τ) * (isUnit_basis c (σ * τ)).unit :=
        Units.ext (basis_mul_basis σ τ)
      simpa [hc, ← MulOpposite.op_mul] using congrArg (fun u ↦ MulOpposite.op (u⁻¹).val) hu,
    by
      have hu : (isUnit_basis c 1).unit = Units.map (inc c).toMonoidHom (c.toFun 1 1) :=
        Units.ext basis_one
      simp [hc, hu]⟩

private theorem opHom_inc (h : c * c' = 1) (x : L) : opHom h (inc c' x) = .op (inc c x) := by
  simp [opHom]

private theorem opHom_basis (h : c * c' = 1) (σ : L ≃ₐ[K] L) :
    opHom h (basis c' σ) = .op ↑(isUnit_basis c σ).unit⁻¹ :=
  lift_basis ..

private theorem opComm_opHom_comp (h : c * c' = 1) (h' : c' * c = 1) :
    (AlgHom.opComm (opHom h')).comp (opHom h) = .id K _ := by
  refine algHom_ext (fun x ↦ by simp [opHom_inc]) fun σ ↦ ?_
  -- The homomorphism `opHom h'` sends `u_σ` to `op u'_σ⁻¹`, so it sends `u_σ⁻¹` to `op u'_σ`.
  have hu : Units.map (opHom h').toMonoidHom (isUnit_basis c σ).unit =
      Units.opEquiv.symm (.op (isUnit_basis c' σ).unit⁻¹) := Units.ext (opHom_basis h' σ)
  simpa [opHom_basis] using congrArg (fun u ↦ (u⁻¹).val.unop) hu

/-- **The opposite of a crossed product.** For cocycles with `c * c' = 1`, that is `c' = c⁻¹`, the
crossed product of `c'` is the opposite of the crossed product of `c`. The isomorphism is the
identity on `L` and sends each basis element `u_σ` to the inverse of the basis element `u_σ` for
`c`. The equation is a hypothesis so that `c'` can be given in another form than `c⁻¹`. -/
def opEquiv (h : c * c' = 1) : CrossedProduct c' ≃ₐ[K] (CrossedProduct c)ᵐᵒᵖ :=
  .ofAlgHom (opHom h) (AlgHom.opComm (opHom (mul_comm c c' ▸ h)))
    (AlgHom.ext fun a ↦ MulOpposite.unop_injective <| by
      simpa using DFunLike.congr_fun (opComm_opHom_comp (mul_comm c c' ▸ h) h) a.unop)
    (opComm_opHom_comp h _)

/-- `opEquiv` is the identity on `L`. -/
@[simp]
theorem opEquiv_inc (h : c * c' = 1) (x : L) : opEquiv h (inc c' x) = .op (inc c x) := by
  simp [opEquiv, opHom_inc]

/-- `opEquiv` sends the basis element `u_σ` to the inverse of the basis element `u_σ`. -/
@[simp]
theorem opEquiv_basis (h : c * c' = 1) (σ : L ≃ₐ[K] L) :
    opEquiv h (basis c' σ) = .op ↑(isUnit_basis c σ).unit⁻¹ := by
  simp [opEquiv, opHom_basis]

/-- The inverse of `opEquiv` is the identity on `L`. -/
@[simp]
theorem opEquiv_symm_op_inc (h : c * c' = 1) (x : L) :
    (opEquiv h).symm (.op (inc c x)) = inc c' x := by
  rw [AlgEquiv.symm_apply_eq, opEquiv_inc]

/-- The inverse of `opEquiv` sends the basis element `u_σ` to the inverse of the basis element
`u_σ`. -/
@[simp]
theorem opEquiv_symm_op_basis (h : c * c' = 1) (σ : L ≃ₐ[K] L) :
    (opEquiv h).symm (.op (basis c σ)) = ↑(isUnit_basis c' σ).unit⁻¹ := by
  simp [opEquiv, opHom_basis]

end TauCeti.CrossedProduct
