/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Basic
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The infimum of a sum of two powers

For exponents `u < 0 < v` and coefficients `P, Q ≥ 0`, the function

`c ↦ P c ^ u + Q c ^ v`

on `(0, ∞)` balances a decreasing and an increasing power. Its infimum is

`M = (v - u) (P / v) ^ (v / (v - u)) (Q / -u) ^ (-u / (v - u))`,

attained when `P` and `Q` are positive (`TauCeti.isLeast_mul_rpow_add_mul_rpow`) and approached
as `c → 0` or `c → ∞` when one coefficient vanishes, in which case `M = 0`
(`TauCeti.isGLB_mul_rpow_add_mul_rpow`).

With the weights `w₁ = v / (v - u)` and `w₂ = -u / (v - u)`, which sum to `1`, the sum is the
weighted arithmetic mean `w₁ z₁ + w₂ z₂` of `z₁ = P c ^ u / w₁` and `z₂ = Q c ^ v / w₂`, while
their weighted geometric mean `z₁ ^ w₁ z₂ ^ w₂` equals `M` for every `c`, because the powers of
`c` cancel: `u w₁ + v w₂ = 0`. The inequality of arithmetic and geometric means
(`Real.geom_mean_le_arith_mean2_weighted`) gives `M ≤ P c ^ u + Q c ^ v`, with equality at the
scale `c` where `z₁ = z₂` (`Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos`).

Such sums arise when an estimate holds at every scale with a constant of this form, for instance
in Marcinkiewicz interpolation between two finite exponents
(`TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_of_memLp_of_ne_top`).

## Main results

* `TauCeti.le_mul_rpow_add_mul_rpow`: `M ≤ P c ^ u + Q c ^ v` for every `c > 0`.
* `TauCeti.isLeast_mul_rpow_add_mul_rpow`: for `P, Q > 0` the value `M` is attained.
* `TauCeti.isGLB_mul_rpow_add_mul_rpow`: for `P, Q ≥ 0` the value `M` is the infimum.
-/

public section

open Set Real

namespace TauCeti

variable {u v P Q c : ℝ}

/-- The weights `w₁ = v / (v - u)` and `w₂ = -u / (v - u)` sum to `1`. -/
private theorem div_sub_add_neg_div_sub (hu : u < 0) (hv : 0 < v) :
    v / (v - u) + -u / (v - u) = 1 := by
  rw [← add_div, div_eq_one_iff_eq (by linarith)]
  ring

/-- The powers of the scale cancel in the weighted geometric mean: `u w₁ + v w₂ = 0`. -/
private theorem mul_div_sub_add_mul_neg_div_sub (u v : ℝ) :
    u * (v / (v - u)) + v * (-u / (v - u)) = 0 := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, show u * v + v * -u = 0 by ring, zero_div]

/-- The weighted geometric mean of `z₁ = P c ^ u / w₁` and `z₂ = Q c ^ v / w₂`, with the weights
`w₁ = v / (v - u)` and `w₂ = -u / (v - u)`, does not depend on `c`. -/
private theorem rpow_mul_rpow_eq (hu : u < 0) (hv : 0 < v) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hc : 0 < c) :
    ((v - u) / v * P * c ^ u) ^ (v / (v - u)) * ((v - u) / -u * Q * c ^ v) ^ (-u / (v - u)) =
      (v - u) * (P / v) ^ (v / (v - u)) * (Q / -u) ^ (-u / (v - u)) := by
  have hk : 0 < v - u := by linarith
  rw [show (v - u) / v * P * c ^ u = (v - u) * (P / v * c ^ u) by ring,
    show (v - u) / -u * Q * c ^ v = (v - u) * (Q / -u * c ^ v) by ring,
    mul_rpow_mul_mul_rpow_of_add_eq_one hk.le (div_sub_add_neg_div_sub hu hv),
    mul_rpow (div_nonneg hP hv.le) (rpow_nonneg hc.le _), ← rpow_mul hc.le,
    mul_rpow (div_nonneg hQ (neg_pos.2 hu).le) (rpow_nonneg hc.le _), ← rpow_mul hc.le]
  calc (v - u) * ((P / v) ^ (v / (v - u)) * c ^ (u * (v / (v - u))) *
        ((Q / -u) ^ (-u / (v - u)) * c ^ (v * (-u / (v - u)))))
      = (v - u) * (P / v) ^ (v / (v - u)) * (Q / -u) ^ (-u / (v - u)) *
          c ^ (u * (v / (v - u)) + v * (-u / (v - u))) := by
        rw [rpow_add hc]
        ring
    _ = (v - u) * (P / v) ^ (v / (v - u)) * (Q / -u) ^ (-u / (v - u)) := by
        rw [mul_div_sub_add_mul_neg_div_sub, rpow_zero, mul_one]

/-- **The sum of two powers is bounded below.** For `u < 0 < v`, `P, Q ≥ 0` and `c > 0`,

`(v - u) (P / v) ^ (v / (v - u)) (Q / -u) ^ (-u / (v - u)) ≤ P c ^ u + Q c ^ v`. -/
theorem le_mul_rpow_add_mul_rpow (hu : u < 0) (hv : 0 < v) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hc : 0 < c) :
    (v - u) * (P / v) ^ (v / (v - u)) * (Q / -u) ^ (-u / (v - u)) ≤ P * c ^ u + Q * c ^ v := by
  have hk : 0 < v - u := by linarith
  have hu' : 0 < -u := neg_pos.2 hu
  have hu0 : u ≠ 0 := hu.ne
  have hk0 : v - u ≠ 0 := hk.ne'
  rw [← rpow_mul_rpow_eq hu hv hP hQ hc]
  refine (geom_mean_le_arith_mean2_weighted (div_nonneg hv.le hk.le) (div_nonneg hu'.le hk.le)
    (mul_nonneg (mul_nonneg (div_nonneg hk.le hv.le) hP) (rpow_nonneg hc.le _))
    (mul_nonneg (mul_nonneg (div_nonneg hk.le hu'.le) hQ) (rpow_nonneg hc.le _))
    (div_sub_add_neg_div_sub hu hv)).trans_eq ?_
  field_simp

/-- **The infimum of a sum of two powers is attained.** For `u < 0 < v` and `P, Q > 0`, the least
value of `c ↦ P c ^ u + Q c ^ v` on `(0, ∞)` is
`(v - u) (P / v) ^ (v / (v - u)) (Q / -u) ^ (-u / (v - u))`. -/
theorem isLeast_mul_rpow_add_mul_rpow (hu : u < 0) (hv : 0 < v) (hP : 0 < P) (hQ : 0 < Q) :
    IsLeast ((fun c ↦ P * c ^ u + Q * c ^ v) '' Ioi 0)
      ((v - u) * (P / v) ^ (v / (v - u)) * (Q / -u) ^ (-u / (v - u))) := by
  refine ⟨?_, ?_⟩
  · have hk : 0 < v - u := by linarith
    have hu' : 0 < -u := neg_pos.2 hu
    have hu0 : u ≠ 0 := hu.ne
    have hk0 : v - u ≠ 0 := hk.ne'
    have hQ0 : Q ≠ 0 := hQ.ne'
    -- At the scale `c` with `c ^ (v - u) = -u P / (v Q)` the two entries `z₁, z₂` agree.
    set R := -u * P / (v * Q) with hR_def
    have hR : 0 < R := div_pos (mul_pos hu' hP) (mul_pos hv hQ)
    set c := R ^ (v - u)⁻¹ with hc_def
    have hc : 0 < c := rpow_pos_of_pos hR _
    have hcv : c ^ v = c ^ u * R := by
      rw [← rpow_inv_rpow hR.le hk0, ← hc_def, ← rpow_add hc]
      congr 1
      ring
    have hz : (v - u) / v * P * c ^ u = (v - u) / -u * Q * c ^ v := by
      rw [hcv, hR_def]
      field_simp
    refine ⟨c, hc, ?_⟩
    rw [← rpow_mul_rpow_eq hu hv hP.le hQ.le hc, (geom_mean_eq_arith_mean2_weighted_iff_of_pos
      (div_pos hv hk) (div_pos hu' hk)
      (mul_nonneg (mul_nonneg (div_nonneg hk.le hv.le) hP.le) (rpow_nonneg hc.le _))
      (mul_nonneg (mul_nonneg (div_nonneg hk.le hu'.le) hQ.le) (rpow_nonneg hc.le _))
      (div_sub_add_neg_div_sub hu hv)).2 hz]
    field_simp
  · rintro _ ⟨c, hc, rfl⟩
    exact le_mul_rpow_add_mul_rpow hu hv hP.le hQ.le hc

/-- **The infimum of a sum of two powers.** For `u < 0 < v` and `P, Q ≥ 0`, the infimum of
`c ↦ P c ^ u + Q c ^ v` on `(0, ∞)` is
`(v - u) (P / v) ^ (v / (v - u)) (Q / -u) ^ (-u / (v - u))`. It is attained when `P, Q > 0`
(`TauCeti.isLeast_mul_rpow_add_mul_rpow`), and it is `0` when `P = 0` or `Q = 0`. -/
theorem isGLB_mul_rpow_add_mul_rpow (hu : u < 0) (hv : 0 < v) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    IsGLB ((fun c ↦ P * c ^ u + Q * c ^ v) '' Ioi 0)
      ((v - u) * (P / v) ^ (v / (v - u)) * (Q / -u) ^ (-u / (v - u))) := by
  have hk : 0 < v - u := by linarith
  rcases hP.eq_or_lt with rfl | hP
  · rw [zero_div, zero_rpow (div_pos hv hk).ne', mul_zero, zero_mul]
    simpa only [zero_mul, zero_add] using isGLB_mul_rpow_of_ne_zero hv.ne' hQ
  rcases hQ.eq_or_lt with rfl | hQ
  · rw [zero_div, zero_rpow (div_pos (neg_pos.2 hu) hk).ne', mul_zero]
    simpa only [zero_mul, add_zero] using isGLB_mul_rpow_of_ne_zero hu.ne hP.le
  exact (isLeast_mul_rpow_add_mul_rpow hu hv hP hQ).isGLB

end TauCeti
