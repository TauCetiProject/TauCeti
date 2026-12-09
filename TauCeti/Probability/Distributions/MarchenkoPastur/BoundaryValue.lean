/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform
import TauCeti.Basic.Complex.OfRealSub

/-!
# Boundary values of the Marchenko–Pastur transform on the bulk

For an aspect ratio `y > 0`, write `m(z) = ∫ (t - z)⁻¹ d(marchenkoPastur y)(t)`. At a point `x > 0`
of the closed bulk `[(1 - √y)², (1 + √y)²]` the discriminant `(x + y - 1)² - 4 y x` of the real
quadratic `y x w² + (x + y - 1) w + 1 = 0` is nonpositive, so its roots are the conjugate pair

`r = (1 - y - x) / (2 y x) + i √(4 y x - (x + y - 1)²) / (2 y x)` and `conj r`,

with `Im r ≥ 0`. We show that `m(z) → r` as `z → x` through the upper half-plane. The proof is
quantitative and uses only the quadratic equation of `m` off the support: subtracting the real
quadratic at `x` from the quadratic at `z` gives

`y x (m - r) (m - conj r) = -(z - x) m (y m + 1)`,

the quadratic itself bounds `|m(z)|` near `x ≠ 0`, and `|m - r| ≤ |m - conj r|` because `m` and
`r` lie in the closed upper half-plane. Hence `|m(z) - r|² = O(|z - x|)`; no root selection or
continuity of a square-root branch is needed, and the edges, where `r` is real, are included.

Ledoit and Péché's nonlinear-shrinkage weight is `δ(x) = x / |1 - y - y x m(x + i0)|²`. For the
identity population, `ν = δ₁`, the sample law is `MP_y`; there `w = 1 - y - y z m(z)` solves
`w² - (1 - y + z) w + z = 0`, so on the bulk its boundary value has `|w|² = x` (the product of the
two conjugate roots of `w² - (1 - y + x) w + x`), and the weight is identically `1`, matching
`uᵢ* I uᵢ = 1` for the identity population.

## Main results

* `TauCeti.Probability.tendsto_resolventTransform_marchenkoPastur_of_mem_Icc`: on the closed bulk,
  `m(z) → r` as `z → x` with `Im z > 0`.
* `TauCeti.Probability.tendsto_resolventTransform_marchenkoPastur_add_mul_I_of_mem_Icc`: the
  vertical form `m(x + i ε) → r` as `ε → 0⁺`.
* `TauCeti.Probability.tendsto_pi_inv_mul_im_resolventTransform_marchenkoPastur_of_mem_Icc`:
  Stieltjes inversion recovers the Marchenko–Pastur density from the boundary value.
* `TauCeti.Probability.one_sub_sub_mul_resolventTransform_marchenkoPastur_quadratic_eq_zero`: off
  the support, `w = 1 - y - y z m(z)` satisfies `w² - (1 - y + z) w + z = 0`.
* `TauCeti.Probability.normSq_one_sub_sub_mul_add_mul_I_eq_of_mem_Icc`: on the closed bulk,
  `|1 - y - y x r|² = x`.
* `TauCeti.Probability.tendsto_div_normSq_one_sub_sub_mul_resolventTransform_marchenkoPastur`: the
  Ledoit–Péché weight of `MP_y` tends to `1` on the closed bulk.

## References

* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*,
  2nd ed., Springer, 2010, §3.3.1.
* O. Ledoit, S. Péché, *Eigenvectors of some large sample covariance matrix ensembles*,
  Probab. Theory Related Fields 151 (2011), 233–264, Theorem 1.4 and equation (13).
-/

public section

noncomputable section

open MeasureTheory Complex Set Filter
open scoped NNReal Topology Real

namespace TauCeti.Probability

variable {y : ℝ≥0} {x : ℝ} {z : ℂ}

/-- On the closed bulk of `MP_y`, the discriminant `(x + y - 1)² - 4 y x` is nonpositive. -/
private lemma add_sub_one_sq_le_four_mul_mul
    (hx : x ∈ Icc ((1 - √(y : ℝ)) ^ 2) ((1 + √(y : ℝ)) ^ 2)) :
    (x + y - 1) ^ 2 ≤ 4 * y * x := by
  have h := add_sub_one_sq_sub_four_mul_mul_eq y x
  nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hx.1)]

/-- At a nonzero point off the support, the quadratic equation bounds the Marchenko–Pastur
transform: `|m(z)| ≤ 1 + (|z + y - 1| + 1) / (y |z|)`. -/
private lemma norm_resolventTransform_marchenkoPastur_le (hy : 0 < y)
    (hz : z ∉ ((↑) : ℝ → ℂ) '' (marchenkoPastur y).support) (hz0 : z ≠ 0) :
    ‖resolventTransform (marchenkoPastur y) z‖ ≤ 1 + (‖z + y - 1‖ + 1) / (y * ‖z‖) := by
  set m := resolventTransform (marchenkoPastur y) z
  have hq : (y : ℂ) * z * (m * m) = -((z + y - 1) * m + 1) := by
    linear_combination resolventTransform_marchenkoPastur_quadratic_eq_zero hz
  have hyz : 0 < (y : ℝ) * ‖z‖ := mul_pos hy (norm_pos_iff.2 hz0)
  have h1 : y * ‖z‖ * ‖m‖ ^ 2 ≤ ‖z + y - 1‖ * ‖m‖ + 1 := by
    have h := congrArg norm hq
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg y.coe_nonneg]
      at h
    calc (y : ℝ) * ‖z‖ * ‖m‖ ^ 2 = ‖(z + y - 1) * m + 1‖ := by rw [← h]; ring
      _ ≤ ‖z + y - 1‖ * ‖m‖ + 1 := by
        simpa [norm_mul] using norm_add_le ((z + y - 1) * m) 1
  have hnn : 0 ≤ (‖z + y - 1‖ + 1) / (y * ‖z‖) := by positivity
  rcases le_or_gt ‖m‖ 1 with hm | hm
  · linarith
  · have : ‖m‖ ≤ (‖z + y - 1‖ + 1) / (y * ‖z‖) := by
      rw [le_div_iff₀ hyz]
      nlinarith
    linarith

/-- If `2 y x a = 1 - y - x` and `y x (a² + b²) = 1`, then `a ± i b` are the roots of the real
quadratic `y x w² + (x + y - 1) w + 1`. -/
private lemma mul_sub_mul_sub_eq {a b : ℝ} (ha : 2 * y * x * a = 1 - y - x)
    (hab : y * x * (a ^ 2 + b ^ 2) = 1) (w : ℂ) :
    (y : ℂ) * x * ((w - (a + b * I)) * (w - (a - b * I))) =
      y * x * (w * w) + (x + y - 1) * w + 1 := by
  have ha' : (2 * y * x * a : ℂ) = 1 - y - x := by exact_mod_cast ha
  have hab' : (y * x * (a ^ 2 + b ^ 2) : ℂ) = 1 := by exact_mod_cast hab
  linear_combination (-w) * ha' + hab' - (y : ℂ) * x * (b : ℂ) ^ 2 * I_sq

/-- In the upper half-plane, comparing the quadratic equation of `m = m_{MP_y}` at `z` with the
real quadratic at `x`, whose roots are `a ± i b` with `b ≥ 0`, gives
`|m(z) - (a + i b)|² y x ≤ |z - x| |m(z)| (y |m(z)| + 1)`. -/
private lemma sq_norm_resolventTransform_marchenkoPastur_sub_mul_le (hz : 0 < z.im)
    {a b : ℝ} (ha : 2 * y * x * a = 1 - y - x) (hab : y * x * (a ^ 2 + b ^ 2) = 1) (hb : 0 ≤ b) :
    ‖resolventTransform (marchenkoPastur y) z - (a + b * I)‖ ^ 2 * (y * x) ≤
      ‖z - x‖ * (‖resolventTransform (marchenkoPastur y) z‖ *
        (y * ‖resolventTransform (marchenkoPastur y) z‖ + 1)) := by
  set m := resolventTransform (marchenkoPastur y) z
  have hx0 : 0 ≤ x := by
    by_contra! h
    nlinarith [mul_nonneg y.coe_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have hmim : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hkey : (y * x : ℂ) * ((m - (a + b * I)) * (m - (a - b * I))) =
      -((z - x) * (m * (y * m + 1))) := by
    linear_combination mul_sub_mul_sub_eq ha hab m +
      resolventTransform_marchenkoPastur_quadratic_eq_zero
        (notMem_image_ofReal_of_im_ne_zero hz.ne')
  have hnorm : y * x * (‖m - (a + b * I)‖ * ‖m - (a - b * I)‖) =
      ‖z - x‖ * (‖m‖ * ‖y * m + 1‖) := by
    have h := congrArg norm hkey
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg y.coe_nonneg,
      Real.norm_of_nonneg hx0] at h
    simpa only [mul_assoc] using h
  have hym : ‖(y : ℂ) * m + 1‖ ≤ y * ‖m‖ + 1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg y.coe_nonneg] using
      norm_add_le ((y : ℂ) * m) 1
  calc ‖m - (a + b * I)‖ ^ 2 * (y * x)
      ≤ y * x * (‖m - (a + b * I)‖ * ‖m - (a - b * I)‖) := by
        rw [mul_comm, sq]
        gcongr
        -- `m` and `a + i b` lie in the closed upper half-plane, and `a - i b` is the conjugate.
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simpa [← sub_eq_add_neg] using
          normSq_sub_le_normSq_sub_conj (w := a + b * I) hmim.le (by simpa using hb)
    _ = ‖z - x‖ * (‖m‖ * ‖y * m + 1‖) := hnorm
    _ ≤ ‖z - x‖ * (‖m‖ * (y * ‖m‖ + 1)) := by gcongr

/-- On the closed bulk `[(1 - √y)², (1 + √y)²]` of `MP_y`, at `x > 0`, the resolvent transform
`m(z)` tends, as `z → x` through the upper half-plane, to the root
`(1 - y - x) / (2 y x) + i √(4 y x - (x + y - 1)²) / (2 y x)` of
`y x w² + (x + y - 1) w + 1 = 0` in the closed upper half-plane. -/
theorem tendsto_resolventTransform_marchenkoPastur_of_mem_Icc (hy : 0 < y) (hx0 : 0 < x)
    (hx : x ∈ Icc ((1 - √(y : ℝ)) ^ 2) ((1 + √(y : ℝ)) ^ 2)) :
    Tendsto (resolventTransform (marchenkoPastur y)) (𝓝[{w | 0 < w.im}] (x : ℂ))
      (𝓝 ((((1 - y - x) / (2 * y * x) : ℝ) : ℂ) +
        ((√(4 * y * x - (x + y - 1) ^ 2) / (2 * y * x) : ℝ) : ℂ) * I)) := by
  set s := √(4 * (y : ℝ) * x - (x + y - 1) ^ 2)
  set a : ℝ := (1 - y - x) / (2 * y * x)
  set b : ℝ := s / (2 * y * x)
  have hyx : (0 : ℝ) < y * x := mul_pos hy hx0
  have hs : s ^ 2 = 4 * y * x - (x + y - 1) ^ 2 :=
    Real.sq_sqrt (by linarith [add_sub_one_sq_le_four_mul_mul hx])
  have ha : 2 * y * x * a = 1 - y - x := mul_div_cancel₀ _ (by positivity)
  have hab : y * x * (a ^ 2 + b ^ 2) = 1 := by
    simp only [a, b]
    field_simp
    linear_combination hs
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  -- Near `x`, the quadratic equation bounds the transform by `B`.
  set g : ℂ → ℝ := fun z ↦ 1 + (‖z + y - 1‖ + 1) / (y * ‖z‖)
  have hg : ContinuousAt g x := by
    have : (y : ℝ) * ‖(x : ℂ)‖ ≠ 0 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact hyx.ne'
    simp only [g]
    fun_prop (disch := exact this)
  set B := g x + 1
  have hB : 0 ≤ B := by simp only [B, g]; positivity
  have hbound : ∀ᶠ z in 𝓝[{w | 0 < w.im}] (x : ℂ),
      ‖resolventTransform (marchenkoPastur y) z - (a + b * I)‖ ^ 2 ≤
        ‖z - x‖ * (B * (y * B + 1)) / (y * x) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hg.eventually (gt_mem_nhds (lt_add_one (g x))))] with z hz hgz
    have hm : ‖resolventTransform (marchenkoPastur y) z‖ ≤ B :=
      (norm_resolventTransform_marchenkoPastur_le hy (notMem_image_ofReal_of_im_ne_zero hz.ne')
        fun h ↦ by simp [h] at hz).trans hgz.le
    rw [le_div_iff₀ hyx]
    refine (sq_norm_resolventTransform_marchenkoPastur_sub_mul_le hz ha hab hb).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm (by gcongr) (by positivity) hB)
      (norm_nonneg _)
  have hlim : Tendsto (fun z : ℂ ↦ ‖z - x‖ * (B * (y * B + 1)) / (y * x))
      (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 0) := by
    simpa using (((tendsto_norm_sub_self (x : ℂ)).mul_const _).div_const ((y : ℝ) * x)).mono_left
      nhdsWithin_le_nhds
  have hsq := squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hbound hlim
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hroot
  exact tendsto_iff_norm_sub_tendsto_zero.2 hroot

/-- The vertical form of `tendsto_resolventTransform_marchenkoPastur_of_mem_Icc`: on the closed
bulk of `MP_y`, at `x > 0`, `m(x + i ε)` tends as `ε → 0⁺` to
`(1 - y - x) / (2 y x) + i √(4 y x - (x + y - 1)²) / (2 y x)`. -/
theorem tendsto_resolventTransform_marchenkoPastur_add_mul_I_of_mem_Icc (hy : 0 < y)
    (hx0 : 0 < x) (hx : x ∈ Icc ((1 - √(y : ℝ)) ^ 2) ((1 + √(y : ℝ)) ^ 2)) :
    Tendsto (fun ε : ℝ ↦ resolventTransform (marchenkoPastur y) (x + ε * I)) (𝓝[>] 0)
      (𝓝 ((((1 - y - x) / (2 * y * x) : ℝ) : ℂ) +
        ((√(4 * y * x - (x + y - 1) ^ 2) / (2 * y * x) : ℝ) : ℂ) * I)) := by
  refine (tendsto_resolventTransform_marchenkoPastur_of_mem_Icc hy hx0 hx).comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Continuous fun ε : ℝ ↦ (x : ℂ) + ε * I := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using hε

/-- Stieltjes inversion at the boundary value: on the closed bulk of `MP_y`, at `x > 0`,
`π⁻¹ Im m(x + i ε)` tends as `ε → 0⁺` to the Marchenko–Pastur density
`√(((1 + √y)² - x) (x - (1 - √y)²)) / (2 π y x)` of `marchenkoPastur_eq_withDensity`. -/
theorem tendsto_pi_inv_mul_im_resolventTransform_marchenkoPastur_of_mem_Icc (hy : 0 < y)
    (hx0 : 0 < x) (hx : x ∈ Icc ((1 - √(y : ℝ)) ^ 2) ((1 + √(y : ℝ)) ^ 2)) :
    Tendsto (fun ε : ℝ ↦ π⁻¹ * (resolventTransform (marchenkoPastur y) (x + ε * I)).im)
      (𝓝[>] 0) (𝓝 (√(((1 + √(y : ℝ)) ^ 2 - x) * (x - (1 - √(y : ℝ)) ^ 2)) / (2 * π * y * x))) := by
  have h := ((continuous_im.tendsto _).comp
    (tendsto_resolventTransform_marchenkoPastur_add_mul_I_of_mem_Icc hy hx0 hx)).const_mul π⁻¹
  have hd : 4 * (y : ℝ) * x - (x + y - 1) ^ 2 =
      ((1 + √(y : ℝ)) ^ 2 - x) * (x - (1 - √(y : ℝ)) ^ 2) := by
    linear_combination -add_sub_one_sq_sub_four_mul_mul_eq y x
  simp only [Function.comp_def, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add,
    hd] at h
  convert h using 2
  field_simp

/-- Off the support of `MP_y`, `w = 1 - y - y z m(z)` satisfies `w² - (1 - y + z) w + z = 0`: the
quadratic equation of `m` rewritten in the variable of Ledoit–Péché's shrinkage weight. -/
theorem one_sub_sub_mul_resolventTransform_marchenkoPastur_quadratic_eq_zero
    (hz : z ∉ ((↑) : ℝ → ℂ) '' (marchenkoPastur y).support) :
    (1 - y - y * z * resolventTransform (marchenkoPastur y) z) *
        (1 - y - y * z * resolventTransform (marchenkoPastur y) z) -
      (1 - y + z) * (1 - y - y * z * resolventTransform (marchenkoPastur y) z) + z = 0 := by
  linear_combination (y : ℂ) * z * resolventTransform_marchenkoPastur_quadratic_eq_zero hz

/-- On the closed bulk of `MP_y`, the boundary value `w = 1 - y - y x r` of `1 - y - y z m(z)`,
with `r = (1 - y - x) / (2 y x) + i √(4 y x - (x + y - 1)²) / (2 y x)`, has `|w|² = x`. When
`y x = 0` the closed bulk forces `x + y = 1`, and under `t / 0 = 0` both sides are `x² = x`. -/
theorem normSq_one_sub_sub_mul_add_mul_I_eq_of_mem_Icc
    (hx : x ∈ Icc ((1 - √(y : ℝ)) ^ 2) ((1 + √(y : ℝ)) ^ 2)) :
    normSq (1 - y - y * x * ((((1 - y - x) / (2 * y * x) : ℝ) : ℂ) +
      ((√(4 * y * x - (x + y - 1) ^ 2) / (2 * y * x) : ℝ) : ℂ) * I)) = x := by
  have hd := add_sub_one_sq_le_four_mul_mul hx
  rcases eq_or_ne ((y : ℝ) * x) 0 with h0 | h0
  · -- Degenerate case `y x = 0`: then `x + y = 1`, and `1 - y = x` with `x² = x`.
    have h1 : x + y - 1 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (x + y - 1)])
    have hC : (y : ℂ) * x = 0 := by exact_mod_cast h0
    rw [hC, zero_mul, sub_zero, ← ofReal_one, ← ofReal_sub, normSq_ofReal]
    linear_combination ((y : ℝ) - 1) * h1 - h0
  have hs : √(4 * (y : ℝ) * x - (x + y - 1) ^ 2) ^ 2 = 4 * y * x - (x + y - 1) ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h0
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h0
  have hw : 1 - (y : ℂ) - y * x * ((((1 - y - x) / (2 * y * x) : ℝ) : ℂ) +
      ((√(4 * y * x - (x + y - 1) ^ 2) / (2 * y * x) : ℝ) : ℂ) * I) =
      (((1 - y + x) / 2 : ℝ) : ℂ) + ((-√(4 * y * x - (x + y - 1) ^ 2) / 2 : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    ring
  rw [hw, normSq_add_mul_I]
  linear_combination hs / 4

/-- For the identity population `ν = δ₁`, whose sample law is `MP_y`, the Ledoit–Péché
nonlinear-shrinkage weight `x / |1 - y - y x m(z)|²` tends to `1` as `z → x` through the upper
half-plane, at every `x > 0` of the closed bulk: the oracle eigenvalues of the identity are all
`1`. At `y = 0` the closed bulk is `{1}` and the weight is identically `1`. -/
theorem tendsto_div_normSq_one_sub_sub_mul_resolventTransform_marchenkoPastur (hx0 : 0 < x)
    (hx : x ∈ Icc ((1 - √(y : ℝ)) ^ 2) ((1 + √(y : ℝ)) ^ 2)) :
    Tendsto (fun z ↦ x / normSq (1 - y - y * x * resolventTransform (marchenkoPastur y) z))
      (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 1) := by
  rcases eq_zero_or_pos y with rfl | hy
  · have hx1 : x = 1 := by
      simp only [NNReal.coe_zero, Real.sqrt_zero, sub_zero, add_zero, one_pow, mem_Icc] at hx
      exact le_antisymm hx.2 hx.1
    simpa [hx1] using tendsto_const_nhds
  have hcont : Continuous fun w : ℂ ↦ normSq (1 - y - y * x * w) := by fun_prop
  have h := (hcont.tendsto _).comp (tendsto_resolventTransform_marchenkoPastur_of_mem_Icc hy hx0 hx)
  rw [normSq_one_sub_sub_mul_add_mul_I_eq_of_mem_Icc hx] at h
  have h' := (tendsto_const_nhds (x := x)).div h hx0.ne'
  rwa [div_self hx0.ne'] at h'

end TauCeti.Probability
