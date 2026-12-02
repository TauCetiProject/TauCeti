/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Differencing the phase of a hermitian form

Let `ψ : AddChar A Circle` be a character of a commutative star ring with `ψ(z + star z) = 1`,
let `J` be a hermitian matrix with hermitian form `Q(x) = x* J x`, and let `τ + star τ = 1` and
`star b = -b`. Then the phase `x ↦ ψ(τ b (Q(x) - α))` has a quadratic-plus-linear difference:
its quotient between `x + d` and `x` is the constant `ψ(τ b Q(d))` times the linear character
`x ↦ ψ(b (d* J) ⬝ᵥ x)`. Writing `u = d* J x`, hermitian symmetry makes the two cross terms
of `τ b (Q(x + d) - Q(x))` equal to `τ b u` and `τ b (star u)`; after removing the linear part
`b u`, they combine into a trace `z + star z` with `z = τ b (star u)`, which `ψ` kills.

This is the phase identity behind Weyl differencing of quadratic Gauss integrals of hermitian
forms.

## Main results

* `AddChar.conj_mul_quadratic_add`: the difference of the hermitian phase at `x + d` and at `x`.

## References

This is a step of the Weyl differencing bound for class Gauss sums, whose plan follows
`New.Floors.IntegralPlace.enorm_classGaussSum_sq_le` in
`grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix
open scoped ComplexConjugate

namespace AddChar

variable {A ι : Type*} [CommRing A] [StarRing A] [Fintype ι]
  (ψ : AddChar A Circle) (τ : A) (J : Matrix ι ι A) (α b : A)

/-- **Weyl differencing for a hermitian phase.** Let `ψ` be trivial on every `z + star z`, let
`τ + star τ = 1`, let `J` be hermitian and `b` skew. Then the quotient
`ψ(τ b (Q(x + d) - α)) / ψ(τ b (Q(x) - α))`, with `Q(x) = x* J x`, is `ψ(τ b Q(d))` times the
linear character `x ↦ ψ(b (d* J) ⬝ᵥ x)`. -/
theorem conj_mul_quadratic_add (hψ : ∀ z, ψ (z + star z) = 1) (hτ : τ + star τ = 1)
    (hb : star b = -b) (hJ : J.IsHermitian) (x d : ι → A) :
    conj (ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ) *
        ψ (τ * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α)) =
      ψ (τ * b * (star d ⬝ᵥ J *ᵥ d)) * ψ ((b • (star d ᵥ* J)) ⬝ᵥ x) := by
  have hp : star x ⬝ᵥ J *ᵥ d = star (star d ⬝ᵥ J *ᵥ x) :=
    (hJ.star_dotProduct_mulVec_comm d x).symm
  have hexp : star (x + d) ⬝ᵥ J *ᵥ (x + d) = star x ⬝ᵥ J *ᵥ x +
      star (star d ⬝ᵥ J *ᵥ x) + star d ⬝ᵥ J *ᵥ x + star d ⬝ᵥ J *ᵥ d := by
    simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add, hp]
    ring
  have hlin : (b • (star d ᵥ* J)) ⬝ᵥ x = b * (star d ⬝ᵥ J *ᵥ x) := by
    rw [smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]
  -- the phase difference is the constant and linear terms plus a trace, which `ψ` kills
  have harg : -(τ * b * (star x ⬝ᵥ J *ᵥ x - α)) +
      τ * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α) =
      (τ * b * (star d ⬝ᵥ J *ᵥ d) + (b • (star d ᵥ* J)) ⬝ᵥ x) +
        (τ * b * star (star d ⬝ᵥ J *ᵥ x) + star (τ * b * star (star d ⬝ᵥ J *ᵥ x))) := by
    simp only [hexp, hlin, star_mul', star_star, hb]
    linear_combination (b * (star d ⬝ᵥ J *ᵥ x)) * hτ
  calc conj (ψ (τ * b * (star x ⬝ᵥ J *ᵥ x - α)) : ℂ) *
        ψ (τ * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α))
      = ψ (-(τ * b * (star x ⬝ᵥ J *ᵥ x - α)) +
          τ * b * (star (x + d) ⬝ᵥ J *ᵥ (x + d) - α)) := by
        rw [map_add_eq_mul, map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
    _ = ψ ((τ * b * (star d ⬝ᵥ J *ᵥ d) + (b • (star d ᵥ* J)) ⬝ᵥ x) +
          (τ * b * star (star d ⬝ᵥ J *ᵥ x) + star (τ * b * star (star d ⬝ᵥ J *ᵥ x)))) := by
        rw [harg]
    _ = _ := by
        rw [map_add_eq_mul, hψ, mul_one]
        simp [map_add_eq_mul]

end AddChar
