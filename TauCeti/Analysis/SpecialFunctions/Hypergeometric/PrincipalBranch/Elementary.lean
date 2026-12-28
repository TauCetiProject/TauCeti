/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.AddSqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Elementary closed forms of the principal Gauss hypergeometric function

This file extends elementary evaluations of `F(a, b; c; w)` (DLMF 15.4) from the unit disk to the
whole domain of the principal branch `Complex.gaussHypergeometric`. The domain is attached to the
hypergeometric argument `w`: for `w = z` it is the cut plane `1 − z ∈ slitPlane`; for `w = z²` it
is `1 − z² ∈ slitPlane`, the doubly cut plane `ℂ \ ((−∞, −1] ∪ [1, ∞))`; for `w = −z²` it is
`1 + z² ∈ slitPlane`, the plane cut along `i (−∞, −1] ∪ i [1, ∞)`. With the principal logarithm,
square root and power, and Mathlib's `Complex.arctan`:

* `z F(1, 1; 2; z) = −log (1 − z)` for `1 − z ∈ slitPlane` (15.4.1);
* `2 z F(1/2, 1; 3/2; z²) = log ((1 + z)/(1 − z))` for `1 − z² ∈ slitPlane` (15.4.2);
* `z F(1/2, 1; 3/2; −z²) = arctan z` for `1 + z² ∈ slitPlane` (15.4.3);
* `z F(1/2, 1/2; 3/2; z²) = −i log (i z + √(1 − z²))`, the principal `arcsin z`, for
  `1 − z² ∈ slitPlane` (15.4.4);
* `z F(1/2, 1/2; 3/2; −z²) = log (z + √(1 + z²))` for `1 + z² ∈ slitPlane` (15.4.5);
* `F(a, b; a; z) = (1 − z)^{−b}` for `1 − z ∈ slitPlane` and `a ∉ {0, −1, −2, …}` (15.4.6);
* `F(a, 1/2 + a; 1/2; z²) = ((1 + z)^{−2a} + (1 − z)^{−2a})/2` for `1 − z² ∈ slitPlane`
  (15.4.7);
* `(2 − 4a) z F(a, 1/2 + a; 3/2; z²) = (1 + z)^{1 − 2a} − (1 − z)^{1 − 2a}` for
  `1 − z² ∈ slitPlane` (15.4.9).

The identities with a factor in front of `F` hold for all `z` of the domain, including `z = 0`,
where the quotient form of the elementary side would be Lean's junk value `0` while
`F(a, b; c; 0) = 1`; the quotient forms are stated for `z ≠ 0` (and `a ≠ 1/2` in 15.4.9). Off the
domain `F` is the junk value `0` of `Complex.gaussHypergeometric`: at `a = 1/2`, `z = −2` the left
side of 15.4.7 is `0` while the right side is `−1/3`.

The binomial identity 15.4.6 follows from Euler's transformation (15.8.1). The other identities
extend the disk versions (in `TauCeti.Analysis.SpecialFunctions.Hypergeometric.Elementary`
and `TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary`) by the
identity theorem on the domain (`Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball`,
`Complex.eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball`), where both sides are
holomorphic. 15.4.3 and 15.4.5 are 15.4.2 at `i z` and 15.4.4 at `−i z`.

## Main results

* `Complex.mul_gaussHypergeometric_one_one_two`, `Complex.gaussHypergeometric_one_one_two`:
  DLMF 15.4.1.
* `Complex.two_mul_mul_gaussHypergeometric_one_half_one_three_halves_sq`,
  `Complex.gaussHypergeometric_one_half_one_three_halves_sq`: DLMF 15.4.2.
* `Complex.mul_gaussHypergeometric_one_half_one_three_halves_neg_sq`,
  `Complex.gaussHypergeometric_one_half_one_three_halves_neg_sq`: DLMF 15.4.3.
* `Complex.mul_gaussHypergeometric_one_half_one_half_three_halves_sq`,
  `Complex.gaussHypergeometric_one_half_one_half_three_halves_sq`: DLMF 15.4.4.
* `Complex.mul_gaussHypergeometric_one_half_one_half_three_halves_neg_sq`,
  `Complex.gaussHypergeometric_one_half_one_half_three_halves_neg_sq`: DLMF 15.4.5.
* `Complex.regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma`,
  `Complex.gaussHypergeometric_eq_one_sub_cpow_neg`: DLMF 15.4.6.
* `Complex.gaussHypergeometric_sq_15_4_7`: DLMF 15.4.7.
* `Complex.mul_gaussHypergeometric_sq_15_4_9`, `Complex.gaussHypergeometric_sq_15_4_9`:
  DLMF 15.4.9.

## References

* NIST *Digital Library of Mathematical Functions*, 15.4.1–15.4.7 and 15.4.9,
  <https://dlmf.nist.gov/15.4>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.1,
  p. 64.

The organisation follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Hypergeometric/Elementary/ElementaryValueTools.lean` and
`DLMF/Hypergeometric/Elementary/ContinuedQuadraticValues.lean`, where the disk identities are
continued to the cut planes.
-/

public section

namespace Complex

open Set

/-- `z ↦ F(a, b; c; z²)` is holomorphic where `1 − z² ∈ slitPlane`. -/
private theorem analyticOnNhd_gaussHypergeometric_sq (a b c : ℂ) :
    AnalyticOnNhd ℂ (fun z => gaussHypergeometric a b c (z ^ 2)) {z | 1 - z ^ 2 ∈ slitPlane} :=
  fun z hz => (analyticOnNhd_gaussHypergeometric a b c (z ^ 2) hz).comp
    (f := fun z : ℂ => z ^ 2) (by fun_prop)

/-- **DLMF 15.4.1** on the cut plane, multiplied out: `z F(1, 1; 2; z) = −log (1 − z)` for
`1 − z ∈ slitPlane`. -/
theorem mul_gaussHypergeometric_one_one_two {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    z * gaussHypergeometric 1 1 2 z = -log (1 - z) := by
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (f := fun w => w * gaussHypergeometric 1 1 2 w) (g := fun w => -log (1 - w))
    (fun w hw => analyticAt_id.mul (analyticOnNhd_gaussHypergeometric 1 1 2 w hw))
    (fun w hw => ((analyticAt_const.sub analyticAt_id).clog hw).neg) (fun w hw => ?_) hz
  have hw' := mem_ball_zero_iff.1 hw
  dsimp only
  rw [gaussHypergeometric_eq_ordinaryHypergeometric _ _ (ne_neg_natCast_of_re_pos (by norm_num))
    hw', mul_ordinaryHypergeometric_one_one_two hw']

/-- **DLMF 15.4.1** on the cut plane: `F(1, 1; 2; z) = −log (1 − z)/z` for `1 − z ∈ slitPlane`,
`z ≠ 0`. -/
theorem gaussHypergeometric_one_one_two {z : ℂ} (hz : 1 - z ∈ slitPlane) (hz₀ : z ≠ 0) :
    gaussHypergeometric 1 1 2 z = -log (1 - z) / z := by
  rw [eq_div_iff hz₀, mul_comm, mul_gaussHypergeometric_one_one_two hz]

/-- **DLMF 15.4.2** on the doubly cut plane, multiplied out:
`2 z F(1/2, 1; 3/2; z²) = log ((1 + z)/(1 − z))` for `1 − z² ∈ slitPlane`. -/
theorem two_mul_mul_gaussHypergeometric_one_half_one_three_halves_sq {z : ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) :
    2 * z * gaussHypergeometric (1 / 2) 1 (3 / 2) (z ^ 2) = log ((1 + z) / (1 - z)) := by
  refine eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball (m := 2)
    (f := fun w => 2 * w * gaussHypergeometric (1 / 2) 1 (3 / 2) (w ^ 2))
    (g := fun w => log ((1 + w) / (1 - w)))
    (fun w hw => (analyticAt_const.mul analyticAt_id).mul
      (analyticOnNhd_gaussHypergeometric_sq _ _ _ w hw))
    (fun w hw => ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
      (slitPlane_ne_zero (one_sub_sq_mem_slitPlane_iff.1 hw).1)).clog
        (one_add_div_one_sub_mem_slitPlane_iff.2 (one_sub_sq_mem_slitPlane_iff.1 hw)))
    (fun w hw => ?_) hz
  dsimp only
  rw [gaussHypergeometric_eq_ordinaryHypergeometric _ _ (ne_neg_natCast_of_re_pos (by norm_num))
    (TauCeti.norm_pow_lt_one (mem_ball_zero_iff.1 hw) two_ne_zero),
    two_mul_mul_ordinaryHypergeometric_one_half_one_three_halves_sq (mem_ball_zero_iff.1 hw)]

/-- **DLMF 15.4.2** on the doubly cut plane:
`F(1/2, 1; 3/2; z²) = log ((1 + z)/(1 − z))/(2 z)` for `1 − z² ∈ slitPlane`, `z ≠ 0`. -/
theorem gaussHypergeometric_one_half_one_three_halves_sq {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane)
    (hz₀ : z ≠ 0) :
    gaussHypergeometric (1 / 2) 1 (3 / 2) (z ^ 2) = log ((1 + z) / (1 - z)) / (2 * z) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hz₀), mul_comm,
    two_mul_mul_gaussHypergeometric_one_half_one_three_halves_sq hz]

/-- **DLMF 15.4.3** on its domain, multiplied out: `z F(1/2, 1; 3/2; −z²) = arctan z` for
`1 + z² ∈ slitPlane`. -/
theorem mul_gaussHypergeometric_one_half_one_three_halves_neg_sq {z : ℂ}
    (hz : 1 + z ^ 2 ∈ slitPlane) :
    z * gaussHypergeometric (1 / 2) 1 (3 / 2) (-z ^ 2) = arctan z := by
  -- 15.4.2 at `z i`, where `(z i)² = −z²`
  have hsq : (z * I) ^ 2 = -z ^ 2 := by linear_combination z ^ 2 * I_sq
  have h := two_mul_mul_gaussHypergeometric_one_half_one_three_halves_sq (z := z * I)
    (by rwa [hsq, sub_neg_eq_add])
  rw [hsq] at h
  rw [arctan]
  linear_combination (-I / 2) * h +
    z * gaussHypergeometric (1 / 2) 1 (3 / 2) (-z ^ 2) * I_sq

/-- **DLMF 15.4.3** on its domain: `F(1/2, 1; 3/2; −z²) = arctan z / z` for
`1 + z² ∈ slitPlane`, `z ≠ 0`. -/
theorem gaussHypergeometric_one_half_one_three_halves_neg_sq {z : ℂ}
    (hz : 1 + z ^ 2 ∈ slitPlane) (hz₀ : z ≠ 0) :
    gaussHypergeometric (1 / 2) 1 (3 / 2) (-z ^ 2) = arctan z / z := by
  rw [eq_div_iff hz₀, mul_comm, mul_gaussHypergeometric_one_half_one_three_halves_neg_sq hz]

/-- **DLMF 15.4.4** on the doubly cut plane, multiplied out:
`z F(1/2, 1/2; 3/2; z²) = −i log (i z + √(1 − z²))`, the principal value of `arcsin z`, for
`1 − z² ∈ slitPlane`. -/
theorem mul_gaussHypergeometric_one_half_one_half_three_halves_sq {z : ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) :
    z * gaussHypergeometric (1 / 2) (1 / 2) (3 / 2) (z ^ 2) =
      -I * log (I * z + sqrt (1 - z ^ 2)) := by
  -- `i w + √(1 − w²)` has positive real part, as `1 + (i w)² = 1 − w²`
  have hmem {w : ℂ} (hw : 1 - w ^ 2 ∈ slitPlane) : I * w + sqrt (1 - w ^ 2) ∈ slitPlane := by
    have hsq : 1 + (I * w) ^ 2 = 1 - w ^ 2 := by linear_combination w ^ 2 * I_sq
    have := add_sqrt_one_add_sq_re_pos (z := I * w) (by rwa [hsq])
    rw [hsq] at this
    exact mem_slitPlane_iff.2 (Or.inl this)
  refine eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball (m := 2)
    (f := fun w => w * gaussHypergeometric (1 / 2) (1 / 2) (3 / 2) (w ^ 2))
    (g := fun w => -I * log (I * w + sqrt (1 - w ^ 2)))
    (fun w hw => analyticAt_id.mul (analyticOnNhd_gaussHypergeometric_sq _ _ _ w hw))
    (DifferentiableOn.analyticOnNhd (fun w hw => (DifferentiableAt.clog
      ((differentiableAt_id.const_mul I).add (DifferentiableAt.comp (g := sqrt)
        (f := fun w : ℂ => 1 - w ^ 2) w (differentiableAt_sqrt hw) (by fun_prop)))
      (hmem hw)).const_mul (-I) |>.differentiableWithinAt)
      (isOpen_setOf_one_sub_pow_mem_slitPlane 2))
    (fun w hw => ?_) hz
  dsimp only
  rw [gaussHypergeometric_eq_ordinaryHypergeometric _ _ (ne_neg_natCast_of_re_pos (by norm_num))
    (TauCeti.norm_pow_lt_one (mem_ball_zero_iff.1 hw) two_ne_zero),
    mul_ordinaryHypergeometric_one_half_one_half_three_halves_sq (mem_ball_zero_iff.1 hw)]

/-- **DLMF 15.4.4** on the doubly cut plane:
`F(1/2, 1/2; 3/2; z²) = −i log (i z + √(1 − z²))/z` for `1 − z² ∈ slitPlane`, `z ≠ 0`. -/
theorem gaussHypergeometric_one_half_one_half_three_halves_sq {z : ℂ}
    (hz : 1 - z ^ 2 ∈ slitPlane) (hz₀ : z ≠ 0) :
    gaussHypergeometric (1 / 2) (1 / 2) (3 / 2) (z ^ 2) =
      -I * log (I * z + sqrt (1 - z ^ 2)) / z := by
  rw [eq_div_iff hz₀, mul_comm, mul_gaussHypergeometric_one_half_one_half_three_halves_sq hz]

/-- **DLMF 15.4.5** on its domain, multiplied out:
`z F(1/2, 1/2; 3/2; −z²) = log (z + √(1 + z²))` for `1 + z² ∈ slitPlane`. -/
theorem mul_gaussHypergeometric_one_half_one_half_three_halves_neg_sq {z : ℂ}
    (hz : 1 + z ^ 2 ∈ slitPlane) :
    z * gaussHypergeometric (1 / 2) (1 / 2) (3 / 2) (-z ^ 2) = log (z + sqrt (1 + z ^ 2)) := by
  -- 15.4.4 at `−i z`, where `(−i z)² = −z²` and `i (−i z) = z`
  have hsq : (-I * z) ^ 2 = -z ^ 2 := by linear_combination z ^ 2 * I_sq
  have hI : I * (-I * z) = z := by linear_combination (-z) * I_sq
  have h := mul_gaussHypergeometric_one_half_one_half_three_halves_sq (z := -I * z)
    (by rwa [hsq, sub_neg_eq_add])
  rw [hsq, hI, sub_neg_eq_add] at h
  linear_combination I * h + (z * gaussHypergeometric (1 / 2) (1 / 2) (3 / 2) (-z ^ 2) -
    log (z + sqrt (1 + z ^ 2))) * I_sq

/-- **DLMF 15.4.5** on its domain: `F(1/2, 1/2; 3/2; −z²) = log (z + √(1 + z²))/z` for
`1 + z² ∈ slitPlane`, `z ≠ 0`. -/
theorem gaussHypergeometric_one_half_one_half_three_halves_neg_sq {z : ℂ}
    (hz : 1 + z ^ 2 ∈ slitPlane) (hz₀ : z ≠ 0) :
    gaussHypergeometric (1 / 2) (1 / 2) (3 / 2) (-z ^ 2) = log (z + sqrt (1 + z ^ 2)) / z := by
  rw [eq_div_iff hz₀, mul_comm, mul_gaussHypergeometric_one_half_one_half_three_halves_neg_sq hz]

/-- The regularized binomial identity (DLMF 15.4.6) on the cut plane, including at
nonpositive integer values of the common parameter. -/
theorem regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma (a b : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b a z = (1 - z) ^ (-b) / Gamma a := by
  have h := regularizedGaussHypergeometric_neg_natCast_eq_regularizedGaussHGFun (a - b) a 0 hz
  simp only [Nat.cast_zero, neg_zero, regularizedGaussHGFun_zero_left] at h
  rw [regularizedGaussHypergeometric_euler, sub_self, zero_sub, h, div_eq_mul_inv]

/-- **DLMF 15.4.6**. Cancelling equal parameters gives the binomial function when
the common parameter is outside the poles of Gamma. -/
theorem gaussHypergeometric_eq_one_sub_cpow_neg {a : ℂ} (b : ℂ) {z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b a z = (1 - z) ^ (-b) := by
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma a b hz,
    mul_div_cancel₀ _ (Gamma_ne_zero ha)]

/-- `w ↦ (1 + w)^s ± (1 − w)^s` is holomorphic where `1 − w² ∈ slitPlane`. -/
private theorem analyticOnNhd_one_add_cpow_add_one_sub_cpow (s ε : ℂ) :
    AnalyticOnNhd ℂ (fun w : ℂ => (1 + w) ^ s + ε * (1 - w) ^ s)
      {z | 1 - z ^ 2 ∈ slitPlane} :=
  DifferentiableOn.analyticOnNhd (fun _ hw => (((differentiableAt_const _).add differentiableAt_id
    |>.cpow (differentiableAt_const s) (one_sub_sq_mem_slitPlane_iff.1 hw).2).add
      (((differentiableAt_const _).sub differentiableAt_id |>.cpow (differentiableAt_const s)
        (one_sub_sq_mem_slitPlane_iff.1 hw).1).const_mul ε)).differentiableWithinAt)
    (isOpen_setOf_one_sub_pow_mem_slitPlane 2)

/-- **DLMF 15.4.7** on the doubly cut plane:
`F(a, 1/2 + a; 1/2; z²) = ((1 + z)^{−2a} + (1 − z)^{−2a})/2` for `1 − z² ∈ slitPlane`. At
`a = 1/2`, `z = −2`, off the domain, the left side is the junk value `0` and the right side is
`−1/3`. -/
theorem gaussHypergeometric_sq_15_4_7 (a : ℂ) {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) :
    gaussHypergeometric a (1 / 2 + a) (1 / 2) (z ^ 2) =
      ((1 + z) ^ (-(2 * a)) + (1 - z) ^ (-(2 * a))) / 2 := by
  refine eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball (m := 2)
    (f := fun w => gaussHypergeometric a (1 / 2 + a) (1 / 2) (w ^ 2))
    (g := fun w => ((1 + w) ^ (-(2 * a)) + (1 - w) ^ (-(2 * a))) / 2)
    (analyticOnNhd_gaussHypergeometric_sq _ _ _)
    (fun w hw => by
      simpa using (analyticOnNhd_one_add_cpow_add_one_sub_cpow (-(2 * a)) 1 w hw).div_const)
    (fun w hw => ?_) hz
  dsimp only
  rw [gaussHypergeometric_def, regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
    (TauCeti.norm_pow_lt_one (mem_ball_zero_iff.1 hw) two_ne_zero), add_comm (1 / 2) a,
    neg_mul_eq_neg_mul,
    Gamma_one_half_mul_regularizedGaussHGFun_add_one_half_one_half_sq a (mem_ball_zero_iff.1 hw)]

/-- **DLMF 15.4.9** on the doubly cut plane, multiplied out:
`(2 − 4a) z F(a, 1/2 + a; 3/2; z²) = (1 + z)^{1 − 2a} − (1 − z)^{1 − 2a}` for
`1 − z² ∈ slitPlane`. -/
theorem mul_gaussHypergeometric_sq_15_4_9 (a : ℂ) {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) :
    (2 - 4 * a) * z * gaussHypergeometric a (1 / 2 + a) (3 / 2) (z ^ 2) =
      (1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a) := by
  refine eqOn_setOf_one_sub_pow_mem_slitPlane_of_eqOn_ball (m := 2)
    (f := fun w => (2 - 4 * a) * w * gaussHypergeometric a (1 / 2 + a) (3 / 2) (w ^ 2))
    (g := fun w => (1 + w) ^ (1 - 2 * a) - (1 - w) ^ (1 - 2 * a))
    (fun w hw => (analyticAt_const.mul analyticAt_id).mul
      (analyticOnNhd_gaussHypergeometric_sq _ _ _ w hw))
    (fun w hw => by
      simpa [← sub_eq_add_neg] using analyticOnNhd_one_add_cpow_add_one_sub_cpow (1 - 2 * a) (-1)
        w hw)
    (fun w hw => ?_) hz
  dsimp only
  rw [← Gamma_one_half_mul_mul_regularizedGaussHGFun_add_one_half_three_halves_sq a
    (mem_ball_zero_iff.1 hw), gaussHypergeometric_def,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
      (TauCeti.norm_pow_lt_one (mem_ball_zero_iff.1 hw) two_ne_zero),
    add_comm (1 / 2) a, Gamma_three_halves_eq_Gamma_one_half_div_two]
  ring

/-- **DLMF 15.4.9** on the doubly cut plane:
`F(a, 1/2 + a; 3/2; z²) = ((1 + z)^{1 − 2a} − (1 − z)^{1 − 2a})/((2 − 4a) z)` for
`1 − z² ∈ slitPlane`, `z ≠ 0` and `a ≠ 1/2`. -/
theorem gaussHypergeometric_sq_15_4_9 {a z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) (hz₀ : z ≠ 0)
    (ha : a ≠ 1 / 2) :
    gaussHypergeometric a (1 / 2 + a) (3 / 2) (z ^ 2) =
      ((1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a)) / ((2 - 4 * a) * z) := by
  have ha' : 2 - 4 * a ≠ 0 := fun h => ha (by linear_combination -h / 4)
  rw [eq_div_iff (mul_ne_zero ha' hz₀), mul_comm, mul_gaussHypergeometric_sq_15_4_9 a hz]

end Complex
