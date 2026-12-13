/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Real positive-definite functions

A real function `C : G → ℝ` on an additive commutative group is positive definite when its
coercion `fun h ↦ (C h : ℂ)` is, in the sense of `TauCeti.IsPositiveDefiniteSub`. These are the
covariance functions of second-order stationary random fields: the covariance
`C(h) = cov(Z(s + h), Z s)` of such a field is a real positive-definite function, and every real
positive-definite function arises this way.

This file reads the complex theory for real functions. Complex coefficients may be replaced by
real ones: `C` is positive definite exactly when the real kernel `(s, t) ↦ C(s − t)` is
positive semidefinite, which is the form in which a covariance kernel is given. The continuity
estimate and uniform continuity of real positive-definite functions are
`TauCeti.abs_sub_le_sqrt_of_isPositiveDefiniteSub` and
`TauCeti.uniformContinuous_of_isPositiveDefiniteSub`.

## Main results

* `TauCeti.isPositiveDefiniteSub_ofReal_iff_posSemidef`: a real function is positive definite if
  and only if its real kernel `(s, t) ↦ C(s − t)` is positive semidefinite.

## References

* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Proposition 1.1 and its
  proof, p. 4.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §2.3,
  pp. 19–21.
-/

public section

open scoped ComplexOrder

namespace TauCeti

variable {G : Type*} [AddCommGroup G] {C : G → ℝ}

/-- A real function `C` is positive definite exactly when its real kernel `(s, t) ↦ C(s − t)` is
positive semidefinite: for a real function, real coefficients suffice. The kernel is then
symmetric, so `C` is even. -/
theorem isPositiveDefiniteSub_ofReal_iff_posSemidef :
    IsPositiveDefiniteSub (fun h ↦ (C h : ℂ)) ↔ (Matrix.of fun s t : G ↦ C (s - t)).PosSemidef := by
  refine isPositiveDefiniteSub_iff_posSemidef.trans ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · simpa [Matrix.map] using hC.map_re
  · refine (congrArg Matrix.PosSemidef ?_).mp hC.map_ofReal
    ext s t
    simp

end TauCeti
