/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.Sqrt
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

The identities hold near `0` for Mathlib's series `₂F₁`
(`TauCeti.ordinaryHypergeometric_quadratic_15_8_13_eventuallyEq`,
`TauCeti.ordinaryHypergeometric_quadratic_15_8_18_eventuallyEq`,
`TauCeti.ordinaryHypergeometric_quadratic_15_8_20_eventuallyEq`), and the principal branch is the
series near `0`. Both sides are holomorphic on the regions, which are connected, so the identity
theorem extends them. Holomorphy of the right sides rests on the arguments staying in the cut
plane: `1 − (z/(2 − z))² = (2s/(1 + s²))²` with `s = √(1 − z)` in the right half-plane, and
`1 − 4z(1 − z) = (1 − 2z)²` with `Re(1 − 2z) > 0`.

## Main results

* `Complex.gaussHypergeometric_eventuallyEq_ordinaryHypergeometric`: near `0`, the principal
  branch is the series `₂F₁` when the third parameter is not a nonpositive integer.
* `Complex.one_sub_div_two_sub_sq_mem_slitPlane`: `z ↦ (z/(2 − z))²` maps the cut plane into
  itself.
* `Complex.one_sub_four_mul_mul_one_sub_mem_slitPlane`: `z ↦ 4z(1 − z)` maps the half-plane
  `Re z < 1/2` into the cut plane.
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

/-- Near `0`, the principal branch `F(a, b; c; ·)` is Mathlib's series `₂F₁ a b c` when
`c ∉ {0, −1, −2, …}`. -/
theorem gaussHypergeometric_eventuallyEq_ordinaryHypergeometric (a b : ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) : gaussHypergeometric a b c =ᶠ[𝓝 0] ₂F₁ a b c :=
  eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun _ hw =>
    gaussHypergeometric_eq_ordinaryHypergeometric a b hc (mem_ball_zero_iff.mp hw)

/-- The map `z ↦ (z/(2 − z))²` sends the cut plane `1 − z ∈ slitPlane` into itself. -/
theorem one_sub_div_two_sub_sq_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    1 - (z / (2 - z)) ^ 2 ∈ slitPlane := by
  -- With `s = √(1 − z)` in the right half-plane, `1 − (z/(2 − z))² = v²` for
  -- `v = 2 (s + s⁻¹)⁻¹`, which is in the right half-plane too.
  set s := sqrt (1 - z)
  have hs : 0 < s.re := (sqrt_re_pos_iff _).2 hz
  have hs₀ : s ≠ 0 := fun h => by simp [h] at hs
  have hinv : 0 < (s + s⁻¹).re := by
    rw [add_re, inv_re]
    exact add_pos hs (div_pos hs (normSq_pos.2 hs₀))
  have hinv₀ : s + s⁻¹ ≠ 0 := fun h => by simp [h] at hinv
  have hv : 0 < (2 * (s + s⁻¹)⁻¹).re := by
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, inv_re]
    exact mul_pos two_pos (div_pos hinv (normSq_pos.2 hinv₀))
  have h₁ : 1 + s ^ 2 ≠ 0 := fun h => hinv₀ <| by
    field_simp
    linear_combination h
  have h : 1 - (z / (2 - z)) ^ 2 = 2 * (s + s⁻¹)⁻¹ * (2 * (s + s⁻¹)⁻¹) := by
    rw [show z = 1 - s ^ 2 by rw [sq_sqrt]; ring, show 2 - (1 - s ^ 2) = 1 + s ^ 2 by ring,
      show s + s⁻¹ = (1 + s ^ 2) / s by field_simp; ring]
    field_simp
    ring
  rw [h]
  exact TauCeti.mul_mem_slitPlane_of_re_pos hv hv

/-- The map `z ↦ 4z(1 − z)` sends the half-plane `Re z < 1/2` into the cut plane, since
`1 − 4z(1 − z) = (1 − 2z)²` with `Re(1 − 2z) > 0`. -/
theorem one_sub_four_mul_mul_one_sub_mem_slitPlane {z : ℂ} (hz : z.re < 1 / 2) :
    1 - 4 * z * (1 - z) ∈ slitPlane := by
  have h : 0 < (1 - 2 * z).re := by
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  rw [show 1 - 4 * z * (1 - z) = (1 - 2 * z) * (1 - 2 * z) by ring]
  exact TauCeti.mul_mem_slitPlane_of_re_pos h h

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
    filter_upwards [gaussHypergeometric_eventuallyEq_ordinaryHypergeometric a b hb,
      (gaussHypergeometric_eventuallyEq_ordinaryHypergeometric (a / 2) (a / 2 + 1 / 2)
        hb').comp_tendsto hφ,
      TauCeti.ordinaryHypergeometric_quadratic_15_8_13_eventuallyEq
        fun k hk => hb k (by rw [hk, neg_neg])] with w h₁ h₂ h₃
    rw [Function.comp_apply, Function.comp_apply] at h₂
    rw [h₁, h₃, h₂]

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
    filter_upwards [(gaussHypergeometric_eventuallyEq_ordinaryHypergeometric a b hc).comp_tendsto
        hφ, gaussHypergeometric_eventuallyEq_ordinaryHypergeometric (2 * a) (2 * b) hc,
      TauCeti.ordinaryHypergeometric_quadratic_15_8_18_eventuallyEq
        fun k hk => hc k (by rw [hk, neg_neg])] with w h₁ h₂ h₃
    rw [Function.comp_apply, Function.comp_apply] at h₁
    rw [h₁, h₂, h₃]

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
    filter_upwards [gaussHypergeometric_eventuallyEq_ordinaryHypergeometric a (1 - a) hc,
      (gaussHypergeometric_eventuallyEq_ordinaryHypergeometric (c / 2 - a / 2)
        (c / 2 + a / 2 - 1 / 2) hc).comp_tendsto hφ,
      TauCeti.ordinaryHypergeometric_quadratic_15_8_20_eventuallyEq
        fun k hk => hc k (by rw [hk, neg_neg])] with w h₁ h₂ h₃
    rw [Function.comp_apply, Function.comp_apply] at h₂
    rw [h₁, h₃, h₂]

end Complex
