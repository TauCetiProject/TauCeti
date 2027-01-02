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

open ModuleWithInvolution

/-- The target `R ⧸ {a - ε a*}` of the quadratic refinement is the coinvariants of the involution
`a ↦ ε a*`, the underlying group of the quadratic form parameter. -/
def minFormParameterEquivCoinvariants :
    (R ⧸ minFormParameter R ε) ≃+ (signStar R ε).Coinvariants :=
  QuotientAddGroup.quotientAddEquivOfEq <| AddSubgroup.ext fun a ↦ by
    simp [mem_minFormParameter, signStar_apply]

variable {R ε}

@[simp]
theorem minFormParameterEquivCoinvariants_mk (a : R) :
    minFormParameterEquivCoinvariants R ε (QuotientAddGroup.mk a) =
      Coinvariants.mk (signStar R ε) a :=
  (QuotientAddGroup.quotientAddEquivOfEq_mk _ a).trans (Coinvariants.mk_apply _ a).symm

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
  rw [splitQuadraticRefinement_smul_right, splitQuadraticRefinement_apply,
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
