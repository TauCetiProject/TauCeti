/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Changing coefficients as a semilinear map

For a ring homomorphism `f : R →+* S` of commutative semirings, changing the coefficients of the
polynomials in the variables `σ` along `f` with `MvPolynomial.map f` is additive and sends
`r • p` to `f r • map f p`, so it is an `f`-semilinear map
(`MvPolynomial.mapSemilinear`).

Evaluation at coefficient images simplifies to the coefficient image of evaluation, using
Mathlib's `MvPolynomial.eval₂_comp` in reverse.
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Evaluation at coefficient images is the coefficient image of evaluation.

This is Mathlib's `eval₂_comp` in reverse, with a lambda in place of function composition so
that `simp` can match the expression produced by `eval_map`. -/
@[simp]
theorem eval₂_hom_apply (q : R →+* S) (g : σ → R) (p : MvPolynomial σ R) :
    eval₂ q (fun i => q (g i)) p = q (eval g p) :=
  (eval₂_comp q g p).symm

variable (σ) in
/-- `MvPolynomial.map f` on the polynomials in the variables `σ`, as an `f`-semilinear map. -/
noncomputable def mapSemilinear (f : R →+* S) : MvPolynomial σ R →ₛₗ[f] MvPolynomial σ S where
  toFun := map f
  map_add' := map_add _
  map_smul' r p := by simp [smul_eq_C_mul]

/-- The semilinear change of coefficients applies `MvPolynomial.map f`. -/
@[simp]
theorem mapSemilinear_apply (f : R →+* S) (p : MvPolynomial σ R) :
    mapSemilinear σ f p = map f p :=
  (rfl)

end MvPolynomial
