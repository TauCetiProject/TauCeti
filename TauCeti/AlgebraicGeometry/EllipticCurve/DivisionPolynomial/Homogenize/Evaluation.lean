/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree

/-!
# Homogeneous division polynomials

For a nonsingular Weierstrass curve and `|n| ≥ 2`, multiplication by `n` induces a Lattès map on
the projective line via the `x`-coordinate. See
[J. Milnor, *On Lattès maps*](https://arxiv.org/abs/math/0402147v2), §2.
For `n = 0` the induced map is constant at infinity, and for `n = ±1` it is the identity.

`WeierstrassCurve.aeval_homogenize_Φ_one_zero` and
`WeierstrassCurve.aeval_homogenize_ΨSq_one_zero` show that the degree-`n.natAbs ^ 2`
homogeneous pair sends the infinity representative `![1, 0]` to `(1, 0)`. Thus the induced
projective map fixes infinity when it is defined.

The evaluations use `Polynomial.aeval_homogenize_one_zero`, `WeierstrassCurve.coeff_Φ`, and
`WeierstrassCurve.natDegree_ΨSq_lt`.
-/

public section

namespace WeierstrassCurve

open Polynomial

/-- The degree-`n.natAbs ^ 2` homogenization of the division polynomial `Φ n` evaluates to
`1` at the representative `![1, 0]` of infinity over any `R`-algebra. -/
@[simp↓]
theorem aeval_homogenize_Φ_one_zero {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
    (W : WeierstrassCurve R) (n : ℤ) :
    MvPolynomial.aeval (![1, 0] : Fin 2 → A) ((W.Φ n).homogenize (n.natAbs ^ 2)) = 1 := by
  rw [aeval_homogenize_one_zero, W.coeff_Φ, map_one]

/-- The degree-`n.natAbs ^ 2` homogenization of the division polynomial `ΨSq n` evaluates to
`0` at the representative `![1, 0]` of infinity over any `R`-algebra. -/
@[simp↓]
theorem aeval_homogenize_ΨSq_one_zero {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
    (W : WeierstrassCurve R) (n : ℤ) :
    MvPolynomial.aeval (![1, 0] : Fin 2 → A) ((W.ΨSq n).homogenize (n.natAbs ^ 2)) = 0 := by
  have hcoeff : (W.ΨSq n).coeff (n.natAbs ^ 2) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [W.ΨSq_zero, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (W.natDegree_ΨSq_lt hn)
  rw [aeval_homogenize_one_zero, hcoeff, map_zero]

end WeierstrassCurve
