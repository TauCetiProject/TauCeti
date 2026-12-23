/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Vanishing of a polynomial at the cosines

A real polynomial whose values at `cos a` vanish whenever `sin a ≠ 0` is zero, since `cos` takes
every value in `(-1, 1)` at such angles.

## Main results

* `Polynomial.eq_zero_of_forall_sin_sq_mul_eval_cos`: if `sin a ^ 2 * Q(cos a) = 0` for every real
  `a`, then `Q = 0`.
-/

public section

open Real

namespace Polynomial

/-- A real polynomial `Q` vanishes if `sin a ^ 2 * Q(cos a) = 0` for every real `a`, that is, if
`Q(cos a) = 0` whenever `sin a ≠ 0`: then `Q` vanishes on `(-1, 1)`. -/
theorem eq_zero_of_forall_sin_sq_mul_eval_cos {Q : ℝ[X]}
    (h : ∀ a : ℝ, sin a ^ 2 * Q.eval (cos a) = 0) : Q = 0 := by
  refine eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_)
  intro t ht
  have hs : sin (arccos t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (arccos_pos.mpr ht.2)
    (arccos_lt_pi.mpr ht.1)).ne'
  have := (mul_eq_zero.mp (h (arccos t))).resolve_left (pow_ne_zero 2 hs)
  rwa [cos_arccos ht.1.le ht.2.le] at this

end Polynomial
