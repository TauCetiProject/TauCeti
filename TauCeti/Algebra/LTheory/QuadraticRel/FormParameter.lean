/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.QuadraticRel
public import TauCeti.Algebra.Module.Involution.FormParameter.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The quadratic refinement and the quadratic form parameter

Let `R` be a ring with involution and `ε = ±1`. The quadratic refinement `μ(x) = x ψ x*` of a split
`ε`-quadratic form takes values in `R ⧸ {a - ε a*}`. This is the coinvariants of the module with
involution `R` with the involution `a ↦ ε a*`, the underlying group of the quadratic form parameter
`TauCeti.ModuleWithInvolution.FormParameter.quadratic`. Through this identification the quadratic
refinement is equivariant for the quadratic action of `R`, `μ(r x) = r · μ(x)`, and its restriction
is the symmetrization, `ρ(μ(x)) = x (ψ + ε ψᴴ) x*`.

## Main definitions

* `TauCeti.ModuleWithInvolution.signStar`: `R` with the involution `a ↦ ε a*`.
* `TauCeti.minFormParameterEquivCoinvariants`: the identification of `R ⧸ {a - ε a*}` with the
  coinvariants of `a ↦ ε a*`.

## Main results

* `Matrix.minFormParameterEquivCoinvariants_splitQuadraticRefinement_smul`: the quadratic
  refinement is equivariant for the quadratic action of `R`.
* `Matrix.restriction_minFormParameterEquivCoinvariants_splitQuadraticRefinement`: the restriction
  of the quadratic refinement is the symmetrization `λ(x, x) = x (ψ + ε ψᴴ) x*`.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §5.
* A. Ranicki, *Algebraic and Geometric Surgery* (2002), Proposition 11.9.
-/

public section

open Matrix

namespace TauCeti

variable (R : Type*) [Ring R] [StarRing R] (ε : ℤˣ)

namespace ModuleWithInvolution

/-- The module with involution `R` with the involution `a ↦ ε a*`, for a ring with involution `R`
and a sign `ε`. Its second action is right multiplication by the conjugate, `s ⋆ a = a s*`. -/
def signStar : ModuleWithInvolution R R where
  toAddMonoidHom :=
    { toFun a := (ε : ℤ) • star a
      map_zero' := by rw [star_zero, smul_zero]
      map_add' a b := by rw [star_add, smul_add] }
  involutive' a := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, star_zsmul, star_star, smul_smul,
      Int.units_coe_mul_self, one_smul]
  smul_comm' r s a := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul, star_mul, star_zsmul, star_star,
      mul_smul_comm, smul_smul, Int.units_coe_mul_self, one_smul, mul_assoc]

variable {R ε}

@[simp]
theorem signStar_apply (a : R) : signStar R ε a = (ε : ℤ) • star a :=
  (rfl)

@[simp]
theorem secondAction_signStar_apply (s a : R) : (signStar R ε).secondAction s a = a * star s := by
  rw [secondAction_apply, signStar_apply, signStar_apply, smul_eq_mul, mul_smul_comm, star_zsmul,
    star_mul, star_star, smul_smul, Int.units_coe_mul_self, one_smul]

end ModuleWithInvolution

open ModuleWithInvolution

/-- The target `R ⧸ {a - ε a*}` of the quadratic refinement is the coinvariants of the involution
`a ↦ ε a*`, the underlying group of the quadratic form parameter. -/
def minFormParameterEquivCoinvariants :
    (R ⧸ minFormParameter R ε) ≃+ (signStar R ε).Coinvariants where
  toFun := QuotientAddGroup.lift _ (Coinvariants.mk (signStar R ε)) <| by
    intro a ha
    obtain ⟨b, rfl⟩ := mem_minFormParameter.1 ha
    rw [AddMonoidHom.mem_ker, Coinvariants.mk_eq_zero_iff]
    exact ⟨b, by rw [signStar_apply]⟩
  invFun := Coinvariants.lift _ (QuotientAddGroup.mk' _) fun a => by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem,
      mem_minFormParameter]
    exact ⟨-a, by rw [signStar_apply, star_neg, smul_neg, sub_neg_eq_add, neg_add_eq_sub]⟩
  left_inv x := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [QuotientAddGroup.lift_mk, Coinvariants.lift_mk, QuotientAddGroup.mk'_apply]
  right_inv y := by
    obtain ⟨a, rfl⟩ := Coinvariants.mk_surjective _ y
    rw [Coinvariants.lift_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
  map_add' := map_add _

variable {R ε}

@[simp]
theorem minFormParameterEquivCoinvariants_mk (a : R) :
    minFormParameterEquivCoinvariants R ε (QuotientAddGroup.mk a) =
      Coinvariants.mk (signStar R ε) a := by
  rw [minFormParameterEquivCoinvariants, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    QuotientAddGroup.lift_mk]

@[simp]
theorem minFormParameterEquivCoinvariants_symm_mk (a : R) :
    (minFormParameterEquivCoinvariants R ε).symm (Coinvariants.mk (signStar R ε) a) =
      QuotientAddGroup.mk a := by
  rw [AddEquiv.symm_apply_eq, minFormParameterEquivCoinvariants_mk]

end TauCeti

namespace Matrix

open TauCeti TauCeti.ModuleWithInvolution TauCeti.ModuleWithInvolution.FormParameter

variable {R : Type*} [Ring R] [StarRing R] {ε : ℤˣ} {n : Type*} [Fintype n]

/-- **The quadratic refinement is equivariant** for the quadratic action of `R` on the quadratic
form parameter of `a ↦ ε a*`: `μ(r x) = r · μ(x)`. -/
theorem minFormParameterEquivCoinvariants_splitQuadraticRefinement_smul (ψ : Matrix n n R) (r : R)
    (x : n → R) :
    minFormParameterEquivCoinvariants R ε (ψ.splitQuadraticRefinement ε (r • x)) =
      (quadratic (signStar R ε)).action r
        (minFormParameterEquivCoinvariants R ε (ψ.splitQuadraticRefinement ε x)) := by
  rw [splitQuadraticRefinement_smul, splitQuadraticRefinement_apply,
    minFormParameterEquivCoinvariants_mk, minFormParameterEquivCoinvariants_mk, quadratic_action_mk,
    ModuleWithInvolution.diagonalAction_apply, secondAction_signStar_apply, smul_eq_mul, mul_assoc]

/-- **The restriction of the quadratic refinement is the symmetrization**: for the quadratic form
parameter of `a ↦ ε a*`, `ρ(μ(x)) = x (ψ + ε ψᴴ) x*`. -/
theorem restriction_minFormParameterEquivCoinvariants_splitQuadraticRefinement
    (ψ : Matrix n n R) (x : n → R) :
    (quadratic (signStar R ε)).restriction
        (minFormParameterEquivCoinvariants R ε (ψ.splitQuadraticRefinement ε x)) =
      x ⬝ᵥ (ψ + (ε : ℤ) • ψᴴ) *ᵥ star x := by
  rw [splitQuadraticRefinement_apply, minFormParameterEquivCoinvariants_mk,
    quadratic_restriction_mk, ModuleWithInvolution.norm_apply, signStar_apply,
    dotProduct_add_zsmul_conjTranspose_mulVec_star]

end Matrix
