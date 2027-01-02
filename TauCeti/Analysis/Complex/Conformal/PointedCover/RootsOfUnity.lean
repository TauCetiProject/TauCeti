/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCover.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Pointed covers of the complement of the roots of unity

This file collects the first consequences of having a pointed cover `F` of `ℂ ∖ μ_N`, the complement
of the `N`-th roots of unity, at the base point `0`. The set `ℂ ∖ μ_N` is written
`{x : ℂ | x ^ N ≠ 1}`, which is empty for `N = 0`. The existence of `F` for `N ≥ 2` is not proved
here.

## Main results

* `TauCeti.PointedCover.two_le_of_pow_ne_one`: such a cover can exist only for `N ≥ 2`.
* `TauCeti.PointedCover.one_le_norm_deriv_toFun_zero_of_pow_ne_one`: `1 ≤ ‖F' 0‖`.
-/

public section

namespace TauCeti

namespace PointedCover

open Metric

variable {N : ℕ}

/-- If the complement of the `N`-th roots of unity has a pointed cover at `0`, then `N ≠ 0`, since
`0` lies in that complement. -/
theorem ne_zero_of_pow_ne_one (F : PointedCover {x : ℂ | x ^ N ≠ 1} 0) : N ≠ 0 := by
  rintro rfl
  exact F.base_mem (pow_zero 0)

/-- If the complement of the `N`-th roots of unity has a pointed cover at `0`, then `2 ≤ N`: the
entire function `1 - exp` omits the value `1`, which excludes `N = 1` by Liouville's theorem. -/
theorem two_le_of_pow_ne_one (F : PointedCover {x : ℂ | x ^ N ≠ 1} 0) : 2 ≤ N := by
  have h₀ := F.ne_zero_of_pow_ne_one
  have h₁ : N ≠ 1 := by
    rintro rfl
    have h := F.apply_eq_apply_of_differentiable (f := fun z ↦ 1 - Complex.exp z) (by fun_prop)
      (fun z ↦ by simp) 0 (Real.pi * Complex.I)
    norm_num [Complex.exp_pi_mul_I] at h
  lia

/-- A pointed cover of the complement of the `N`-th roots of unity, based at `0`, has derivative of
norm at least `1` at the origin. This is the extremality of pointed covers applied to the identity
map of the unit disc, which omits the `N`-th roots of unity. -/
theorem one_le_norm_deriv_toFun_zero_of_pow_ne_one (F : PointedCover {x : ℂ | x ^ N ≠ 1} 0) :
    1 ≤ ‖deriv F.toFun 0‖ := by
  simpa using F.norm_deriv_zero_le_norm_deriv_toFun_zero differentiableOn_id
    (fun z hz (h : z ^ N = 1) ↦ (mem_ball_zero_iff.1 hz).ne
      (Complex.norm_eq_one_of_pow_eq_one h F.ne_zero_of_pow_ne_one)) rfl

end PointedCover

end TauCeti
