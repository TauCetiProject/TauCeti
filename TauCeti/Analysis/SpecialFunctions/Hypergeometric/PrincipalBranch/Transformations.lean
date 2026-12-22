/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation

/-!
# Pfaff's and Euler's transformations on the principal cut plane

The transformations of Olver's regularized Gauss function `𝐅(a, b; c; z)` in DLMF 15.8.1
hold on the whole principal cut plane `1 - z ∈ Complex.slitPlane`, for all complex parameters.
Pfaff's transformation replaces the argument by `z / (z - 1)`, which preserves this plane.
In particular, it sends the negative real axis into `[0, 1)`, allowing the continued Gauss
function there to be evaluated by its convergent series.

The proofs extend the series identities `Complex.regularizedGaussHGFun_pfaff_of_re_lt_half`
and `Complex.regularizedGaussHGFun_euler` by the identity theorem.

## References

* NIST Digital Library of Mathematical Functions, 15.8.1, <https://dlmf.nist.gov/15.8>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 2.2.5.
-/

public section

open Filter Set
open scoped Topology

namespace Complex

/-- Pfaff's transformation (DLMF 15.8.1) on the principal cut plane, including at the lower
parameter poles of the unregularized Gauss function. -/
theorem regularizedGaussHypergeometric_pfaff (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z =
      (1 - z) ^ (-a) * regularizedGaussHypergeometric a (c - b) c (z / (z - 1)) := by
  have hg : AnalyticOnNhd ℂ
      (fun w : ℂ => (1 - w) ^ (-a) * regularizedGaussHypergeometric a (c - b) c
        (w / (w - 1))) {w | 1 - w ∈ slitPlane} := by
    intro w hw
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (slitPlane_ne_zero hw)))
    have hw' : 1 - w / (w - 1) ∈ slitPlane := by
      rw [← neg_sub 1 w, div_neg, sub_neg_eq_add,
        TauCeti.one_add_div_one_sub (slitPlane_ne_zero hw), inv_mem_slitPlane_iff]
      exact hw
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw).mul
      ((analyticOnNhd_regularizedGaussHypergeometric a (c - b) c _ hw').comp
        (f := fun v : ℂ => v / (v - 1))
        (analyticAt_id.div (analyticAt_id.sub analyticAt_const) hne))
  refine (analyticOnNhd_regularizedGaussHypergeometric a b c).eqOn_of_preconnected_of_eventuallyEq
    hg isPreconnected_setOf_one_sub_mem_slitPlane (z₀ := 0) (by simp) ?_ hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
  have hnorm := mem_ball_zero_iff.mp hw
  have hre : w.re < 1 / 2 := lt_of_le_of_lt (re_le_norm w) hnorm
  have hnorm' : ‖w‖ < 1 := hnorm.trans (by norm_num)
  simp only [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hnorm',
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
      (norm_div_sub_one_lt_one_of_re_lt_half hre)]
  exact regularizedGaussHGFun_pfaff_of_re_lt_half a b c hnorm' hre

/-- Euler's transformation (DLMF 15.8.1) for the regularized Gauss function on the principal cut
plane, for all complex parameters. -/
theorem regularizedGaussHypergeometric_euler (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * regularizedGaussHypergeometric (c - a) (c - b) c z := by
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (g := fun w => (1 - w) ^ (c - a - b) * regularizedGaussHypergeometric (c - a) (c - b) c w)
    (analyticOnNhd_regularizedGaussHypergeometric a b c)
    (fun w hw => ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw).mul
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _ w hw)) (fun w hw => ?_) hz
  have hnorm := mem_ball_zero_iff.mp hw
  dsimp only
  simp only [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hnorm]
  exact regularizedGaussHGFun_euler a b c hnorm

end Complex
