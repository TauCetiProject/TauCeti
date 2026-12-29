/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Quadratic.Transformation

/-!
# Quadratic transformations of the principal branch

Three of Kummer's quadratic transformations (DLMF 15.8.13, 15.8.18, 15.8.20) hold for the
principal branch `Complex.gaussHypergeometric` on the regions printed with them:

* `F(a, b; 2b; z) = (1 − z/2)^{−a} F(a/2, a/2 + 1/2; b + 1/2; (z/(2 − z))²)` on the cut plane
  `1 − z ∈ slitPlane`, for `2b ∉ {0, −1, −2, …}`;
* `F(a, b; a + b + 1/2; 4z(1 − z)) = F(2a, 2b; a + b + 1/2; z)` on the half-plane `Re z < 1/2`;
* `F(a, 1 − a; c; z) = (1 − z)^{c−1} F(c/2 − a/2, c/2 + a/2 − 1/2; c; 4z(1 − z))` on the
  half-plane `Re z < 1/2`.

The last two hold for all complex parameters: when the common third parameter is a nonpositive
integer, both sides are the junk value `0` of `Complex.gaussHypergeometric`.

When no third parameter is a nonpositive integer, the identities hold near `0` for Mathlib's
series `₂F₁`
(`TauCeti.ordinaryHypergeometric_quadratic_15_8_13_eventuallyEq`,
`TauCeti.ordinaryHypergeometric_quadratic_15_8_18_eventuallyEq`,
`TauCeti.ordinaryHypergeometric_quadratic_15_8_20_eventuallyEq`), and the principal branch is the
series near `0`. Both sides are holomorphic on the regions, which are connected, so the identity
theorem extends the identities to those regions. For `q = −z/(2 − z)`, the identity
`(1 + q)/(1 − q) = 1 − z` puts `q` in the doubly cut plane, so `1 − q² ∈ slitPlane`.
For the other two transformations, `1 − 4z(1 − z) = (1 − 2z)²` with `Re(1 − 2z) > 0`.

## Main results

* `Complex.gaussHypergeometric_quadratic_15_8_13`: DLMF 15.8.13 on the cut plane.
* `Complex.gaussHypergeometric_quadratic_15_8_18`: DLMF 15.8.18 on `Re z < 1/2`.
* `Complex.gaussHypergeometric_quadratic_15_8_20`: DLMF 15.8.20 on `Re z < 1/2`.

## References

* NIST *Digital Library of Mathematical Functions*, 15.8.13, 15.8.18 and 15.8.20,
  <https://dlmf.nist.gov/15.8.iii>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  §3.1, pp. 125–131.
* N. N. Lebedev, *Special Functions and Their Applications*, §9.6, pp. 250–255.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, files
  `DLMF/Hypergeometric/FurtherTransformations/Quadratic.lean`, `LinearAndTerminating.lean` and
  `Cubic.lean`: the three identities for the series `₂F₁` on parts of the unit disk.
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- **A quadratic transformation of the principal branch** (DLMF 15.8.13): on the cut plane
`1 − z ∈ slitPlane` and for `2b ∉ {0, −1, −2, …}`,
`F(a, b; 2b; z) = (1 − z/2)^{−a} F(a/2, a/2 + 1/2; b + 1/2; (z/(2 − z))²)`. -/
theorem gaussHypergeometric_quadratic_15_8_13 (a : ℂ) {b z : ℂ} (hb : ∀ k : ℕ, 2 * b ≠ -k)
    (hz : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b (2 * b) z =
      (1 - z / 2) ^ (-a) *
        gaussHypergeometric (a / 2) (a / 2 + 1 / 2) (b + 1 / 2) ((z / (2 - z)) ^ 2) := by
  -- The third parameter `b + 1/2` of the right side is not a nonpositive integer either.
  have hb' : ∀ k : ℕ, b + 1 / 2 ≠ -k := fun k hk =>
    hb (2 * k + 1) (by push_cast; linear_combination 2 * hk)
  refine (analyticOnNhd_gaussHypergeometric a b (2 * b)).eqOn_of_preconnected_of_eventuallyEq
    (g := fun w => (1 - w / 2) ^ (-a) *
      gaussHypergeometric (a / 2) (a / 2 + 1 / 2) (b + 1 / 2) ((w / (2 - w)) ^ 2))
    (fun w hw => ?_) isPreconnected_setOf_one_sub_mem_slitPlane (z₀ := 0) (by simp) ?_ hz
  · have hw₂ : 1 - w / 2 ∈ slitPlane := by
      simpa [div_eq_inv_mul] using
        one_sub_ofReal_mul_mem_slitPlane hw (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h₂ : 2 - w ≠ 0 := fun h => slitPlane_ne_zero hw₂ (by linear_combination h / 2)
    exact ((analyticAt_const.sub (analyticAt_id.div_const)).cpow analyticAt_const hw₂).mul
      ((analyticOnNhd_gaussHypergeometric _ _ _ _
        (one_sub_div_two_sub_sq_mem_slitPlane hw)).comp
        (f := fun v => (v / (2 - v)) ^ 2) (by fun_prop (disch := exact h₂)))
  · have hφ : Tendsto (fun w : ℂ => (w / (2 - w)) ^ 2) (𝓝 0) (𝓝 0) := by
      have h : ContinuousAt (fun w : ℂ => (w / (2 - w)) ^ 2) 0 := by
        fun_prop (disch := norm_num)
      simpa using h.tendsto
    have heq := TauCeti.ordinaryHypergeometric_quadratic_15_8_13_eventuallyEq
      (a := a) (b := b) (fun k hk => hb k (by rw [hk, neg_neg]))
    refine (gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one
      a b hb (z := 0) (by simp)).trans (heq.trans ?_)
    exact ((gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one
      (a / 2) (a / 2 + 1 / 2) hb' (z := 0) (by simp)).comp_tendsto hφ).symm.mul_left
        (f₃ := fun w : ℂ => (1 - w / 2) ^ (-a))

/-- **A quadratic transformation of the principal branch** (DLMF 15.8.18): on the half-plane
`Re z < 1/2`, `F(a, b; a + b + 1/2; 4z(1 − z)) = F(2a, 2b; a + b + 1/2; z)`. This holds for all
parameters: if `a + b + 1/2 ∈ {0, −1, −2, …}`, both sides are the junk value `0`. -/
theorem gaussHypergeometric_quadratic_15_8_18 (a b : ℂ) {z : ℂ} (hz : z.re < 1 / 2) :
    gaussHypergeometric a b (a + b + 1 / 2) (4 * z * (1 - z)) =
      gaussHypergeometric (2 * a) (2 * b) (a + b + 1 / 2) z := by
  by_cases hc : ∃ k : ℕ, a + b + 1 / 2 = -k
  · obtain ⟨k, hk⟩ := hc
    simp only [hk, gaussHypergeometric_neg_natCast_lower]
  push Not at hc
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := fun w => gaussHypergeometric a b (a + b + 1 / 2) (4 * w * (1 - w)))
    (g := gaussHypergeometric (2 * a) (2 * b) (a + b + 1 / 2))
    (fun w hw => ?_) (fun w hw => ?_) (convex_halfSpace_re_lt (1 / 2)).isPreconnected
    (z₀ := 0) (by norm_num) ?_ hz
  · exact (analyticOnNhd_gaussHypergeometric _ _ _ _
      (one_sub_four_mul_mul_one_sub_mem_slitPlane hw)).comp
      (f := fun v => 4 * v * (1 - v)) (by fun_prop)
  · exact analyticOnNhd_gaussHypergeometric _ _ _ w
      (mem_slitPlane_iff.2 (Or.inl (by rw [sub_re, one_re]; linarith [hw.out])))
  · have hφ : Tendsto (fun w : ℂ => 4 * w * (1 - w)) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun w : ℂ => 4 * w * (1 - w)).tendsto 0
    have heq := TauCeti.ordinaryHypergeometric_quadratic_15_8_18_eventuallyEq
      (a := a) (b := b) (fun k hk => hc k (by rw [hk, neg_neg]))
    refine ((gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one
      a b hc (z := 0) (by simp)).comp_tendsto hφ).trans (heq.trans ?_)
    exact (gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one
      (2 * a) (2 * b) hc (z := 0) (by simp)).symm

/-- **A quadratic transformation of the principal branch** (DLMF 15.8.20): on the half-plane
`Re z < 1/2`, `F(a, 1 − a; c; z) = (1 − z)^{c−1} F(c/2 − a/2, c/2 + a/2 − 1/2; c; 4z(1 − z))`.
This holds for all parameters: if `c ∈ {0, −1, −2, …}`, both sides are the junk value `0`. -/
theorem gaussHypergeometric_quadratic_15_8_20 (a c : ℂ) {z : ℂ} (hz : z.re < 1 / 2) :
    gaussHypergeometric a (1 - a) c z =
      (1 - z) ^ (c - 1) *
        gaussHypergeometric (c / 2 - a / 2) (c / 2 + a / 2 - 1 / 2) c (4 * z * (1 - z)) := by
  by_cases hc : ∃ k : ℕ, c = -k
  · obtain ⟨k, rfl⟩ := hc
    simp only [gaussHypergeometric_neg_natCast_lower, mul_zero]
  push Not at hc
  have h₁ : ∀ w : ℂ, w.re < 1 / 2 → 1 - w ∈ slitPlane := fun w hw =>
    mem_slitPlane_iff.2 (Or.inl (by rw [sub_re, one_re]; linarith))
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := gaussHypergeometric a (1 - a) c)
    (g := fun w => (1 - w) ^ (c - 1) *
      gaussHypergeometric (c / 2 - a / 2) (c / 2 + a / 2 - 1 / 2) c (4 * w * (1 - w)))
    (fun w hw => ?_) (fun w hw => ?_) (convex_halfSpace_re_lt (1 / 2)).isPreconnected
    (z₀ := 0) (by norm_num) ?_ hz
  · exact analyticOnNhd_gaussHypergeometric _ _ _ w (h₁ w hw)
  · exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const (h₁ w hw)).mul
      ((analyticOnNhd_gaussHypergeometric _ _ _ _
        (one_sub_four_mul_mul_one_sub_mem_slitPlane hw)).comp
        (f := fun v => 4 * v * (1 - v)) (by fun_prop))
  · have hφ : Tendsto (fun w : ℂ => 4 * w * (1 - w)) (𝓝 0) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun w : ℂ => 4 * w * (1 - w)).tendsto 0
    have heq := TauCeti.ordinaryHypergeometric_quadratic_15_8_20_eventuallyEq
      (a := a) (c := c) (fun k hk => hc k (by rw [hk, neg_neg]))
    refine (gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one
      a (1 - a) hc (z := 0) (by simp)).trans (heq.trans ?_)
    exact ((gaussHypergeometric_eventuallyEq_ordinaryHypergeometric_of_norm_lt_one
      (c / 2 - a / 2) (c / 2 + a / 2 - 1 / 2) hc (z := 0) (by simp)).comp_tendsto hφ).symm.mul_left
        (f₃ := fun w : ℂ => (1 - w) ^ (c - 1))

end Complex
