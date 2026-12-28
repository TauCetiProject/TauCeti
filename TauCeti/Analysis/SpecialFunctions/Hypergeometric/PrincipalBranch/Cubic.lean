/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.SlitPlane.Cubic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CubicTransformation
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Cubic transformations of the principal Gauss function

This file extends two cubic transformations of the Gauss function from germs at `0`
(`TauCeti.ordinaryHypergeometric_cubic_15_8_31_eventuallyEq`,
`TauCeti.ordinaryHypergeometric_ramanujan_eventuallyEq`) to the regions printed with them in
DLMF §15.8(v), for the principal branch `Complex.gaussHypergeometric`:

* `F(3a, 3a + 1/2; 4a + 2/3; z) = (1 − 9z/8)^{−2a} F(a, a + 1/2; 2a + 5/6; ζ)` with
  `ζ = 27z²(z − 1)/(9z − 8)²`, for `Re z < 8/9` and `4a + 2/3 ∉ {0, −1, −2, …}` (DLMF 15.8.31);
* Ramanujan's transformation
  `F(1/3, 2/3; 1; 1 − ((1 − z)/(1 + 2z))³) = (1 + 2z) F(1/3, 2/3; 1; z³)` on the lens
  `|z − 1/4 ∓ (√3/4) i| < √3/2` between `−1/2` and `1` (DLMF 15.8.33).

On the half-plane `Re z < 8/9` the numbers `1 − z` and `1 − 9z/8` have positive real part, and
`1 − ζ = (4 − 3z)³/(8 − 9z)²` lies in the slit plane
(`Complex.one_sub_twenty_seven_mul_sq_mul_div_mem_slitPlane`). The lens lies in the unit disk,
and the linear fractional map `z ↦ t = (1 − z)/(1 + 2z)` sends it onto the sector
`t ≠ 0 ∧ |arg t| < π/3`, which the cube `t ↦ t³` sends into the slit plane
(`Complex.pow_three_mem_slitPlane_of_abs_im_lt`). So on each region both sides are holomorphic,
and the identity theorem extends the germ identity from a neighbourhood of `0` to the whole
(convex) region.

## Main results

* `Complex.gaussHypergeometric_cubic_15_8_31`: DLMF 15.8.31 for `Re z < 8/9`.
* `Complex.gaussHypergeometric_ramanujan`: DLMF 15.8.33 on the lens.

## References

* NIST Digital Library of Mathematical Functions, 15.8.31 and 15.8.33,
  <https://dlmf.nist.gov/15.8.v>.
* B. C. Berndt, S. Bhargava and F. G. Garvan, *Ramanujan's theories of elliptic functions to
  alternative bases*, Trans. Amer. Math. Soc. 347 (1995), 4163–4244.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Hypergeometric/FurtherTransformations/Cubic.lean` (`cubic_map_mem_cutPlane`,
  `cubic_transformation`), from which the argument estimate for the cubic map and the extension of
  DLMF 15.8.31 are adapted.
-/

public section

namespace Complex

open Filter Set
open scoped Real Topology

/-- After a continuous substitution fixing zero, the principal branch agrees locally with
the series for admissible lower parameters. -/
private theorem gaussHypergeometric_comp_eventuallyEq_ordinaryHypergeometric
    (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) {f : ℂ → ℂ}
    (hf : ContinuousAt f 0) (h0 : f 0 = 0) :
    (fun z => gaussHypergeometric a b c (f z)) =ᶠ[𝓝 0] fun z => ₂F₁ a b c (f z) := by
  filter_upwards [hf.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 one_pos)]
    with z hz
  exact gaussHypergeometric_eq_ordinaryHypergeometric a b hc (mem_ball_zero_iff.mp hz)

/-- **DLMF 15.8.31** for the principal branch: if `4a + 2/3 ∉ {0, −1, −2, …}` and `Re z < 8/9`, then
`F(3a, 3a + 1/2; 4a + 2/3; z) = (1 − 9z/8)^{−2a} F(a, a + 1/2; 2a + 5/6; 27z²(z − 1)/(9z − 8)²)`,
with the principal power. -/
theorem gaussHypergeometric_cubic_15_8_31 {a z : ℂ} (h : ∀ k : ℕ, 4 * a + 2 / 3 ≠ -k)
    (hz : z.re < 8 / 9) :
    gaussHypergeometric (3 * a) (3 * a + 1 / 2) (4 * a + 2 / 3) z =
      (1 - 9 / 8 * z) ^ (-(2 * a)) *
        gaussHypergeometric a (a + 1 / 2) (2 * a + 5 / 6)
          (27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2) := by
  -- The third parameter `2a + 5/6` of the right side is not a nonpositive integer either.
  have ha : ∀ k : ℕ, (k : ℂ) ≠ -(4 * a + 2 / 3) := fun k hk => h k (by rw [hk, neg_neg])
  have h' : ∀ k : ℕ, 2 * a + 5 / 6 ≠ -k := by
    have hab : ∀ k : ℕ, (k : ℂ) ≠ -(2 * (2 * a) + 2 * (1 / 3)) := by
      convert ha using 1
      ring_nf
    intro k hk
    exact TauCeti.natCast_ne_neg_add_add_half hab k (by linear_combination hk)
  let U : Set ℂ := {w | w.re < 8 / 9}
  have hmem : ∀ {w}, w ∈ U ↔ w.re < 8 / 9 := by simp [U]
  have hU : ∀ w ∈ U, 1 - w ∈ slitPlane ∧ 1 - 9 / 8 * w ∈ slitPlane ∧ 9 * w - 8 ≠ 0 := by
    intro w hw
    have hw' := hmem.mp hw
    refine ⟨mem_slitPlane_iff.2 (Or.inl ?_), mem_slitPlane_iff.2 (Or.inl ?_),
      neg_ne_zero.mp (ne_zero_of_re_pos ?_)⟩
    · simp only [sub_re, one_re, sub_pos]
      linarith
    · simp only [sub_re, one_re, mul_re, div_ofNat_re, re_ofNat, div_ofNat_im, im_ofNat,
        zero_div, zero_mul, sub_zero, sub_pos]
      linarith
    · simp only [neg_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith
  have hL : AnalyticOnNhd ℂ (gaussHypergeometric (3 * a) (3 * a + 1 / 2) (4 * a + 2 / 3)) U :=
    fun w hw => analyticOnNhd_gaussHypergeometric _ _ _ w (hU w hw).1
  have hR : AnalyticOnNhd ℂ (fun w => (1 - 9 / 8 * w) ^ (-(2 * a)) *
      gaussHypergeometric a (a + 1 / 2) (2 * a + 5 / 6)
        (27 * w ^ 2 * (w - 1) / (9 * w - 8) ^ 2)) U := by
    intro w hw
    refine ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const
      (hU w hw).2.1).mul ?_
    exact (analyticOnNhd_gaussHypergeometric _ _ _ _
      (one_sub_twenty_seven_mul_sq_mul_div_mem_slitPlane (hmem.mp hw))).comp
        (f := fun w : ℂ => 27 * w ^ 2 * (w - 1) / (9 * w - 8) ^ 2)
        (by fun_prop (disch := exact pow_ne_zero 2 (hU w hw).2.2))
  -- Near `0` both Gauss functions are given by their series.
  have hcont : ContinuousAt (fun w : ℂ => 27 * w ^ 2 * (w - 1) / (9 * w - 8) ^ 2) 0 := by
    fun_prop (disch := norm_num)
  have hev : gaussHypergeometric (3 * a) (3 * a + 1 / 2) (4 * a + 2 / 3) =ᶠ[𝓝 0]
      fun w => (1 - 9 / 8 * w) ^ (-(2 * a)) * gaussHypergeometric a (a + 1 / 2) (2 * a + 5 / 6)
        (27 * w ^ 2 * (w - 1) / (9 * w - 8) ^ 2) := by
    filter_upwards [TauCeti.ordinaryHypergeometric_cubic_15_8_31_eventuallyEq ha,
      gaussHypergeometric_comp_eventuallyEq_ordinaryHypergeometric (3 * a) (3 * a + 1 / 2)
        h (f := fun z => z) continuousAt_id rfl,
      gaussHypergeometric_comp_eventuallyEq_ordinaryHypergeometric a (a + 1 / 2) h' hcont
        (by simp)] with w hw h1 h2
    rw [h1, h2, hw]
  have h0 : (0 : ℂ) ∈ U := by norm_num [U]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hL hR
    (convex_halfSpace_re_lt _).isPreconnected h0 hev (hmem.mpr hz)

/-- **Ramanujan's cubic transformation** (DLMF 15.8.33) for the principal branch: on the lens
`|z − 1/4 − (√3/4) i| < √3/2`, `|z − 1/4 + (√3/4) i| < √3/2`, which is the set where
`t ≠ 0 ∧ |arg t| < π/3` for `t = (1 − z)/(1 + 2z)`,
`F(1/3, 2/3; 1; 1 − ((1 − z)/(1 + 2z))³) = (1 + 2z) F(1/3, 2/3; 1; z³)`. -/
theorem gaussHypergeometric_ramanujan {z : ℂ}
    (hz : ‖z - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖z - (1 / 4 - √3 / 4 * I)‖ < √3 / 2) :
    gaussHypergeometric (1 / 3) (2 / 3) 1 (1 - ((1 - z) / (1 + 2 * z)) ^ 3) =
      (1 + 2 * z) * gaussHypergeometric (1 / 3) (2 / 3) 1 (z ^ 3) := by
  set L : Set ℂ := Metric.ball (1 / 4 + √3 / 4 * I) (√3 / 2) ∩
    Metric.ball (1 / 4 - √3 / 4 * I) (√3 / 2)
  have hmem : ∀ {w}, w ∈ L ↔
      ‖w - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖w - (1 / 4 - √3 / 4 * I)‖ < √3 / 2 := by
    intro w
    simp only [L, mem_inter_iff, Metric.mem_ball, dist_eq_norm]
  have h1 : ∀ k : ℕ, (1 : ℂ) ≠ -k := ne_neg_natCast_of_re_pos (by norm_num)
  have hL : AnalyticOnNhd ℂ (fun w => gaussHypergeometric (1 / 3) (2 / 3) 1
      (1 - ((1 - w) / (1 + 2 * w)) ^ 3)) L := by
    intro w hw
    have hw₂ := one_add_two_mul_ne_zero_of_mem_ramanujanLens (hmem.mp hw)
    have hw₃ := one_sub_div_one_add_two_mul_pow_three_mem_slitPlane_of_mem_ramanujanLens
      (hmem.mp hw)
    exact (analyticOnNhd_gaussHypergeometric _ _ _ _ (by simpa using hw₃)).comp
      (f := fun w : ℂ => 1 - ((1 - w) / (1 + 2 * w)) ^ 3) (by fun_prop (disch := exact hw₂))
  have hR : AnalyticOnNhd ℂ (fun w => (1 + 2 * w) *
      gaussHypergeometric (1 / 3) (2 / 3) 1 (w ^ 3)) L := by
    intro w hw
    have hw₁ := norm_lt_one_of_mem_ramanujanLens (hmem.mp hw)
    refine (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul ?_
    exact (analyticOnNhd_gaussHypergeometric _ _ _ _ (one_sub_mem_slitPlane_of_norm_lt_one
      (TauCeti.norm_pow_lt_one hw₁ three_ne_zero))).comp
        (f := fun w : ℂ => w ^ 3) (by fun_prop)
  have h0 : (0 : ℂ) ∈ L := hmem.mpr (mem_ramanujanLens_iff.mpr (by simp))
  -- Near `0` both Gauss functions are given by their series.
  have hcont : ContinuousAt (fun w : ℂ => 1 - ((1 - w) / (1 + 2 * w)) ^ 3) 0 := by
    fun_prop (disch := norm_num)
  have hev : (fun w => gaussHypergeometric (1 / 3) (2 / 3) 1
      (1 - ((1 - w) / (1 + 2 * w)) ^ 3)) =ᶠ[𝓝 0]
      fun w => (1 + 2 * w) * gaussHypergeometric (1 / 3) (2 / 3) 1 (w ^ 3) := by
    filter_upwards [TauCeti.ordinaryHypergeometric_ramanujan_eventuallyEq,
      gaussHypergeometric_comp_eventuallyEq_ordinaryHypergeometric (1 / 3) (2 / 3) h1 hcont
        (by simp),
      gaussHypergeometric_comp_eventuallyEq_ordinaryHypergeometric (1 / 3) (2 / 3) h1
        (f := fun w => w ^ 3) (by fun_prop) (by simp)] with w hw hw₁ hw₂
    rw [hw₁, hw₂, hw]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hL hR
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected h0 hev
    (hmem.mpr hz)

end Complex
