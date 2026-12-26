/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CubicTransformation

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
`|arg t| < π/3`, which the cube `t ↦ t³` sends into the slit plane
(`Complex.pow_three_mem_slitPlane_of_abs_im_lt`). So on each region both sides are holomorphic,
and the identity theorem extends the germ identity from a neighbourhood of `0` to the whole
(convex) region.

## Main results

* `Complex.pow_three_mem_slitPlane_of_abs_im_lt`: `t³ ∈ slitPlane` for `|Im t| < √3 Re t`.
* `Complex.one_sub_twenty_seven_mul_sq_mul_div_mem_slitPlane`: the map `z ↦ ζ` sends the
  half-plane `Re z < 8/9` into the cut plane `ℂ \ [1, ∞)`.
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
open scoped ComplexConjugate Real Topology

/-- If `|Im t| < √3 Re t`, that is `|arg t| < π/3` and `t ≠ 0`, then `t³` lies in the slit plane. -/
theorem pow_three_mem_slitPlane_of_abs_im_lt {t : ℂ} (h : |t.im| < √3 * t.re) :
    t ^ 3 ∈ slitPlane := by
  have hre : 0 < t.re := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) (Real.sqrt_nonneg 3)
  have hsq : t.im ^ 2 < 3 * t.re ^ 2 := by
    have := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at this
  rw [mem_slitPlane_iff]
  by_cases hy : t.im = 0
  · left
    have : (t ^ 3).re = t.re ^ 3 := by simp [pow_succ, hy]
    rw [this]
    positivity
  · right
    have : (t ^ 3).im = t.im * (3 * t.re ^ 2 - t.im ^ 2) := by
      simp only [pow_succ, pow_zero, one_mul, mul_im, mul_re]
      ring
    rw [this]
    exact mul_ne_zero hy (by linarith)

/-- The cubic map `ζ(z) = 27z²(z − 1)/(9z − 8)²` sends the half-plane `Re z < 8/9` into the cut
plane: `1 − ζ(z) = (4 − 3z)³/(8 − 9z)²` lies in the slit plane. -/
theorem one_sub_twenty_seven_mul_sq_mul_div_mem_slitPlane {z : ℂ} (hz : z.re < 8 / 9) :
    1 - 27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2 ∈ slitPlane := by
  -- By symmetry under conjugation we may assume `Im z ≤ 0`.
  wlog hy : z.im ≤ 0 generalizing z
  · rw [← conj_mem_slitPlane]
    convert this (z := conj z) (by simpa using hz) (by rw [conj_im]; linarith) using 1
    simp [map_ofNat]
  set p : ℂ := 4 / 3 - z with hp
  set q : ℂ := 8 / 9 - z with hq
  have hqre : 0 < q.re := by simpa [hq] using (by linarith : z.re < 8 / 9)
  have hpre : 0 < p.re := by simpa [hp] using (by linarith : z.re < 4 / 3)
  have hp0 : p ≠ 0 := fun h => by simp [h] at hpre
  have hq0 : q ≠ 0 := fun h => by simp [h] at hqre
  have hval : 1 - 27 * z ^ 2 * (z - 1) / (9 * z - 8) ^ 2 =
      ((3⁻¹ : ℝ) : ℂ) * exp ((3 : ℕ) • log p - (2 : ℕ) • log q) := by
    rw [exp_sub, exp_nsmul, exp_nsmul, exp_log hp0, exp_log hq0,
      show z = 8 / 9 - q by rw [hq]; ring, show p = 4 / 9 + q by rw [hp, hq]; ring,
      show 9 * (8 / 9 - q) - 8 = -(9 * q) by ring]
    field_simp
    push_cast
    ring
  -- `Im z ≤ 0`, so `0 ≤ arg p ≤ arg q < π/2`, because `p = q + 4/9` lies further right.
  have hpim : p.im = q.im := by simp [hp, hq]
  have hqim : 0 ≤ q.im := by simpa [hq] using hy
  have hpq : 0 ≤ arg p ∧ arg p ≤ arg q := by
    have hnq : 0 < ‖q‖ := norm_pos_iff.2 hq0
    have hle : ‖q‖ ≤ ‖p‖ := by
      rw [← sq_le_sq₀ hnq.le (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
        normSq_apply, normSq_apply, hpim]
      have : q.re ≤ p.re := by norm_num [hp, hq]
      nlinarith
    refine ⟨arg_nonneg_iff.2 (hpim ▸ hqim), ?_⟩
    rw [arg_of_re_nonneg hpre.le, arg_of_re_nonneg hqre.le, hpim]
    exact Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hqim hnq hle)
  have hq2 : arg q < π / 2 := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hqre))).2
  have him : ((3 : ℕ) • log p - (2 : ℕ) • log q).im = 3 * arg p - 2 * arg q := by
    simp [log_im]
  rw [hval]
  refine TauCeti.ofReal_mul_mem_slitPlane (by norm_num) (exp_mem_slitPlane.2 ?_)
  rw [him, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
  linarith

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
  have h' : ∀ k : ℕ, 2 * a + 5 / 6 ≠ -k := fun k hk =>
    h (2 * k + 1) (by push_cast; linear_combination 2 * hk)
  set U : Set ℂ := {w | w.re < 8 / 9}
  have hU : ∀ w ∈ U, 1 - w ∈ slitPlane ∧ 1 - 9 / 8 * w ∈ slitPlane ∧ 9 * w - 8 ≠ 0 := by
    intro w hw
    have hw' : w.re < 8 / 9 := hw
    refine ⟨mem_slitPlane_iff.2 (Or.inl ?_), mem_slitPlane_iff.2 (Or.inl ?_), fun h => ?_⟩
    · simp only [sub_re, one_re, sub_pos]
      linarith
    · simp only [sub_re, one_re, mul_re, div_ofNat_re, re_ofNat, div_ofNat_im, im_ofNat,
        zero_div, zero_mul, sub_zero, sub_pos]
      linarith
    · have := congrArg re h
      simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, zero_re] at this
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
      (one_sub_twenty_seven_mul_sq_mul_div_mem_slitPlane hw)).comp
        (f := fun w : ℂ => 27 * w ^ 2 * (w - 1) / (9 * w - 8) ^ 2)
        (by fun_prop (disch := exact pow_ne_zero 2 (hU w hw).2.2))
  -- Near `0` both Gauss functions are given by their series.
  have hcont : ContinuousAt (fun w : ℂ => 27 * w ^ 2 * (w - 1) / (9 * w - 8) ^ 2) 0 := by
    fun_prop (disch := norm_num)
  have hev : gaussHypergeometric (3 * a) (3 * a + 1 / 2) (4 * a + 2 / 3) =ᶠ[𝓝 0]
      fun w => (1 - 9 / 8 * w) ^ (-(2 * a)) * gaussHypergeometric a (a + 1 / 2) (2 * a + 5 / 6)
        (27 * w ^ 2 * (w - 1) / (9 * w - 8) ^ 2) := by
    filter_upwards [TauCeti.ordinaryHypergeometric_cubic_15_8_31_eventuallyEq
        (fun k hk => h k (by rw [hk, neg_neg])), Metric.ball_mem_nhds 0 one_pos,
      hcont.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds 0 one_pos)] with w hw h1 h2
    rw [gaussHypergeometric_eq_ordinaryHypergeometric _ _ h (mem_ball_zero_iff.1 h1),
      gaussHypergeometric_eq_ordinaryHypergeometric _ _ h' (mem_ball_zero_iff.1 h2), hw]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hL hR
    (convex_halfSpace_re_lt _).isPreconnected
    (show (0 : ℂ).re < 8 / 9 by norm_num) hev hz

/-- The disk `|z − 1/4 − b i| < √3/2` with `b² = 3/16` is `2|z|² < 1 + Re z + 4b Im z`. -/
private theorem norm_sub_lt_sqrt_three_div_two_iff {z : ℂ} {b : ℝ} (hb : b ^ 2 = 3 / 16) :
    ‖z - (1 / 4 + b * I)‖ < √3 / 2 ↔ 2 * (z.re ^ 2 + z.im ^ 2) < 1 + z.re + 4 * b * z.im := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : (z - (1 / 4 + b * I)).re = z.re - 1 / 4 := by simp
  have him : (z - (1 / 4 + b * I)).im = z.im - b := by simp
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), ← normSq_eq_norm_sq, normSq_apply, hre, him]
  constructor <;> intro h <;> nlinarith

/-- The lens `|z − 1/4 ∓ (√3/4) i| < √3/2` is the set of `z` with `2|z|² + √3 |Im z| < 1 + Re z`. -/
private theorem mem_ramanujanLens_iff {z : ℂ} :
    (‖z - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖z - (1 / 4 - √3 / 4 * I)‖ < √3 / 2) ↔
      2 * (z.re ^ 2 + z.im ^ 2) + √3 * |z.im| < 1 + z.re := by
  have hb : (√3 / 4) ^ 2 = 3 / 16 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h₁ := norm_sub_lt_sqrt_three_div_two_iff (z := z) hb
  have h₂ := norm_sub_lt_sqrt_three_div_two_iff (z := z) (b := -(√3 / 4)) (by rwa [neg_sq])
  push_cast at h₁ h₂
  rw [neg_mul, ← sub_eq_add_neg] at h₂
  rw [h₁, h₂]
  have hs := Real.sqrt_nonneg 3
  rcases abs_cases z.im with ⟨h, hy⟩ | ⟨h, hy⟩ <;> rw [h] <;>
    exact ⟨fun h' => by linarith [h'.1, h'.2], fun h' => ⟨by nlinarith, by nlinarith⟩⟩

/-- On the lens `2|z|² + √3 |Im z| < 1 + Re z`, `z` lies in the unit disk, `1 + 2z ≠ 0`, and
`((1 − z)/(1 + 2z))³` lies in the slit plane. -/
private theorem ramanujanLens_aux {z : ℂ}
    (hz : 2 * (z.re ^ 2 + z.im ^ 2) + √3 * |z.im| < 1 + z.re) :
    ‖z‖ < 1 ∧ 1 + 2 * z ≠ 0 ∧ ((1 - z) / (1 + 2 * z)) ^ 3 ∈ slitPlane := by
  have hy := mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg z.im)
  have hx₁ : z.re < 1 := by nlinarith [sq_nonneg z.im]
  have hx₂ : -(1 / 2) < z.re := by nlinarith [sq_nonneg z.im]
  have hz₂ : 1 + 2 * z ≠ 0 := fun h => by
    have := congrArg re h
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, zero_re] at this
    linarith
  refine ⟨?_, hz₂, ?_⟩
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq, normSq_apply]
    nlinarith
  -- `(1 − z)/(1 + 2z) = u/|1 + 2z|²` with `u = (1 − z)(1 + 2 conj z)`, and `|Im u| < √3 Re u`.
  set u := (1 - z) * conj (1 + 2 * z) with hu
  have hure : u.re = 1 + z.re - 2 * (z.re ^ 2 + z.im ^ 2) := by
    simp only [hu, mul_re, conj_re, conj_im, sub_re, sub_im, add_re, add_im, mul_im, one_re,
      one_im, re_ofNat, im_ofNat]
    ring
  have huim : u.im = -(3 * z.im) := by
    simp only [hu, mul_im, conj_re, conj_im, sub_re, sub_im, add_re, add_im, mul_re, one_re,
      one_im, re_ofNat, im_ofNat]
    ring
  have hN : 0 < normSq (1 + 2 * z) := normSq_pos.2 hz₂
  have ht : ((1 - z) / (1 + 2 * z)) ^ 3 = ((normSq (1 + 2 * z) ^ 3)⁻¹ : ℝ) * u ^ 3 := by
    rw [div_eq_mul_inv, inv_def, hu]
    push_cast
    ring
  rw [ht]
  refine TauCeti.ofReal_mul_mem_slitPlane (by positivity) (pow_three_mem_slitPlane_of_abs_im_lt ?_)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [huim, hure, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  nlinarith [Real.sqrt_nonneg 3, abs_nonneg z.im]

/-- **Ramanujan's cubic transformation** (DLMF 15.8.33) for the principal branch: on the lens
`|z − 1/4 − (√3/4) i| < √3/2`, `|z − 1/4 + (√3/4) i| < √3/2`, which is the set where
`|ph((1 − z)/(1 + 2z))| < π/3`,
`F(1/3, 2/3; 1; 1 − ((1 − z)/(1 + 2z))³) = (1 + 2z) F(1/3, 2/3; 1; z³)`. -/
theorem gaussHypergeometric_ramanujan {z : ℂ}
    (hz : ‖z - (1 / 4 + √3 / 4 * I)‖ < √3 / 2 ∧ ‖z - (1 / 4 - √3 / 4 * I)‖ < √3 / 2) :
    gaussHypergeometric (1 / 3) (2 / 3) 1 (1 - ((1 - z) / (1 + 2 * z)) ^ 3) =
      (1 + 2 * z) * gaussHypergeometric (1 / 3) (2 / 3) 1 (z ^ 3) := by
  set L : Set ℂ := Metric.ball (1 / 4 + √3 / 4 * I) (√3 / 2) ∩
    Metric.ball (1 / 4 - √3 / 4 * I) (√3 / 2)
  have hmem : ∀ {w}, w ∈ L ↔ 2 * (w.re ^ 2 + w.im ^ 2) + √3 * |w.im| < 1 + w.re := by
    intro w
    rw [← mem_ramanujanLens_iff, mem_inter_iff, Metric.mem_ball, Metric.mem_ball, dist_eq_norm,
      dist_eq_norm]
  have h1 : ∀ k : ℕ, (1 : ℂ) ≠ -k := ne_neg_natCast_of_re_pos (by norm_num)
  have hL : AnalyticOnNhd ℂ (fun w => gaussHypergeometric (1 / 3) (2 / 3) 1
      (1 - ((1 - w) / (1 + 2 * w)) ^ 3)) L := by
    intro w hw
    obtain ⟨-, hw₂, hw₃⟩ := ramanujanLens_aux (hmem.1 hw)
    exact (analyticOnNhd_gaussHypergeometric _ _ _ _ (by simpa using hw₃)).comp
      (f := fun w : ℂ => 1 - ((1 - w) / (1 + 2 * w)) ^ 3) (by fun_prop (disch := exact hw₂))
  have hR : AnalyticOnNhd ℂ (fun w => (1 + 2 * w) *
      gaussHypergeometric (1 / 3) (2 / 3) 1 (w ^ 3)) L := by
    intro w hw
    have hw₁ := (ramanujanLens_aux (hmem.1 hw)).1
    refine (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul ?_
    exact (analyticOnNhd_gaussHypergeometric _ _ _ _ (one_sub_mem_slitPlane_of_norm_lt_one
      (TauCeti.norm_pow_lt_one hw₁ three_ne_zero))).comp
        (f := fun w : ℂ => w ^ 3) (by fun_prop)
  have h0 : (0 : ℂ) ∈ L := hmem.2 (by simp)
  -- Near `0` both Gauss functions are given by their series.
  have hcont : ContinuousAt (fun w : ℂ => 1 - ((1 - w) / (1 + 2 * w)) ^ 3) 0 := by
    fun_prop (disch := norm_num)
  have hev : (fun w => gaussHypergeometric (1 / 3) (2 / 3) 1
      (1 - ((1 - w) / (1 + 2 * w)) ^ 3)) =ᶠ[𝓝 0]
      fun w => (1 + 2 * w) * gaussHypergeometric (1 / 3) (2 / 3) 1 (w ^ 3) := by
    filter_upwards [TauCeti.ordinaryHypergeometric_ramanujan_eventuallyEq,
      Metric.ball_mem_nhds 0 one_pos,
      hcont.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds 0 one_pos)] with w hw hw₁ hw₂
    rw [gaussHypergeometric_eq_ordinaryHypergeometric _ _ h1 (mem_ball_zero_iff.1 hw₂),
      gaussHypergeometric_eq_ordinaryHypergeometric _ _ h1
        (TauCeti.norm_pow_lt_one (mem_ball_zero_iff.1 hw₁) three_ne_zero), hw]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hL hR
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected h0 hev
    (hmem.2 (mem_ramanujanLens_iff.1 hz))

end Complex
