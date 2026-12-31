/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.NumberTheory.LucasSequence.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.NumberTheory.LucasSequence.Specializations
import TauCeti.NumberTheory.WeilNumber.Basic

/-!
# Real Lucas sequences of the second kind with a nonpositive discriminant

For real parameters `P` and `Q`, the value `lucasV P Q n = xⁿ + yⁿ` is the `n`-th power sum of the
two roots `x`, `y` of `X² - P X + Q` (`TauCeti.lucasV_add_mul`). If `P² ≤ 4 Q`, the roots are
complex of absolute value `√Q`, so `|lucasV P Q n| ≤ 2 √Qⁿ`.

For an adjacency eigenvalue `λ` of a `(q + 1)`-regular graph, `lucasV λ q m` is the contribution of
`λ` to the number of closed non-backtracking walks of length `m`. Among the eigenvalues with
`|λ| ≠ q + 1`, those allowed in a Ramanujan graph are exactly the ones with `λ² ≤ 4 q`, that is
`|λ| ≤ 2 √q`, so this bound controls their contributions.

## Main results

* `TauCeti.abs_lucasV_le_of_sq_le`: if `P² ≤ 4 Q`, then `|lucasV P Q n| ≤ 2 √Qⁿ`.
-/

public section

namespace TauCeti

/-- **Lucas sequences with a nonpositive discriminant.** If `P² ≤ 4 Q`, then
`|lucasV P Q n| ≤ 2 √Qⁿ`: the roots of `X² - P X + Q` have absolute value `√Q`. -/
theorem abs_lucasV_le_of_sq_le {P Q : ℝ} (h : P ^ 2 ≤ 4 * Q) (n : ℕ) :
    |lucasV P Q n| ≤ 2 * √Q ^ n := by
  -- the complex roots `x`, `y` of `X² - P X + Q`, both of absolute value `√Q`
  obtain ⟨x, y, hadd, hmul⟩ := exists_add_eq_and_mul_eq_of_isSquare_discrim (s := (P : ℂ))
    (p := (Q : ℂ)) (IsAlgClosed.isSquare _)
  have hx : ‖x‖ = √Q :=
    norm_eq_sqrt_of_sq_sub_mul_add_eq_zero h (by linear_combination x * hadd - hmul)
  have hy : ‖y‖ = √Q :=
    norm_eq_sqrt_of_sq_sub_mul_add_eq_zero h (by linear_combination y * hadd - hmul)
  have hV : ((lucasV P Q n : ℝ) : ℂ) = x ^ n + y ^ n := by
    rw [← lucasV_add_mul, hadd, hmul]
    exact map_lucasV Complex.ofRealHom P Q n
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hV]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_pow, norm_pow, hx, hy]
  ring

end TauCeti
