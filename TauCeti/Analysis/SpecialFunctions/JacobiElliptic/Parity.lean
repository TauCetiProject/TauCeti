/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville

/-!
# Parity of Neville's theta functions

Neville's `θ_s(·|τ)` is odd and `θ_c(·|τ)`, `θ_d(·|τ)`, `θ_n(·|τ)` are even, like the theta
functions `θ₁` and `θ₂`, `θ₃`, `θ₄` from which they are formed. Hence the square of every Glaisher
quotient is even. All statements hold for every `τ`; for `τ.im ≤ 0` the functions are `0`.

## Main results

* `TauCeti.nevilleTheta_s_neg`, `TauCeti.nevilleTheta_c_neg`, `TauCeti.nevilleTheta_d_neg`,
  `TauCeti.nevilleTheta_n_neg`: the parity of the four Neville thetas.
* `TauCeti.jacobiGlaisherTau_neg_sq`: `pq²` is even.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §2.1.
* NIST *Digital Library of Mathematical Functions*, 22.2.4–22.2.11.
-/

public section

namespace TauCeti

/-- `θ_s(·|τ)` is odd. -/
@[simp]
theorem nevilleTheta_s_neg (τ u : ℂ) : nevilleTheta .s τ (-u) = -nevilleTheta .s τ u := by
  rw [nevilleTheta_s, nevilleTheta_s, neg_div, jacobiThetaOne_neg, mul_neg, neg_div]

/-- `θ_c(·|τ)` is even. -/
@[simp]
theorem nevilleTheta_c_neg (τ u : ℂ) : nevilleTheta .c τ (-u) = nevilleTheta .c τ u := by
  rw [nevilleTheta_c, nevilleTheta_c, neg_div, jacobiThetaTwo_neg]

/-- `θ_d(·|τ)` is even. -/
@[simp]
theorem nevilleTheta_d_neg (τ u : ℂ) : nevilleTheta .d τ (-u) = nevilleTheta .d τ u := by
  rw [nevilleTheta_d, nevilleTheta_d, neg_div, jacobiThetaThree_neg]

/-- `θ_n(·|τ)` is even. -/
@[simp]
theorem nevilleTheta_n_neg (τ u : ℂ) : nevilleTheta .n τ (-u) = nevilleTheta .n τ u := by
  rw [nevilleTheta_n, nevilleTheta_n, neg_div, jacobiThetaFour_neg]

/-- The square of every Glaisher quotient `pq(·|τ)` is even. -/
theorem jacobiGlaisherTau_neg_sq (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q τ (-u) ^ 2 = jacobiGlaisherTau p q τ u ^ 2 := by
  have h (r : JacobiLetter) : nevilleTheta r τ (-u) ^ 2 = nevilleTheta r τ u ^ 2 := by
    cases r <;> simp
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, div_pow, div_pow, h, h]

end TauCeti
