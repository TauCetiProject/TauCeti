/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Polynomial.CauchyBound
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

Cauchy's root bound for that quadratic bounds `|m(z)|` near `x ≠ 0`, and `|m - r| ≤ |m - conj r|`
because `m` and `r` lie in the closed upper half-plane. Hence `|m(z) - r|² = O(|z - x|)`; no root
selection or continuity of a square-root branch is needed, and the edges of the bulk, where `r` is
real, are included as long as `x > 0`.

Ledoit and Péché's nonlinear-shrinkage weight is `δ(x) = x / |1 - y - y x m(x + i0)|²`. For the
identity population, `ν = δ₁`, the sample law is `MP_y`; there `w = 1 - y - y z m(z)` solves
`w² - (1 - y + z) w + z = 0`
(`TauCeti.Probability.one_sub_sub_mul_resolventTransform_marchenkoPastur_quadratic_eq_zero`). For
`y > 0` and `x > 0` in the closed bulk, the boundary value of `w` at `x` has `|w|² = x` (the
product of the two conjugate roots of `w² - (1 - y + x) w + x`), so the weight tends to `1` at
every such `x`, matching `uᵢ* I uᵢ = 1` for the identity population.

## Main results

* `TauCeti.Probability.tendsto_resolventTransform_marchenkoPastur_of_mem_Icc`: for `y > 0` and
  `x > 0` in the closed bulk, `m(z) → r` as `z → x` with `Im z > 0`.
* `TauCeti.Probability.tendsto_resolventTransform_marchenkoPastur_add_mul_I_of_mem_Icc`: for
  `y > 0` and `x > 0` in the closed bulk, the vertical form `m(x + i ε) → r` as `ε → 0⁺`.
* `TauCeti.Probability.tendsto_pi_inv_mul_im_resolventTransform_marchenkoPastur_of_mem_Icc`: for
  `y > 0` and `x > 0` in the closed bulk, Stieltjes inversion recovers the Marchenko–Pastur
  density from the boundary value.
* `TauCeti.Probability.normSq_one_sub_sub_mul_add_mul_I_eq_of_mem_Icc`: an algebraic identity on
  the closed bulk, `|1 - y - y x r|² = x` for the explicit expression `r`; for `y > 0` and `x > 0`,
  `r` is the boundary value of `m` at `x`.
* `TauCeti.Probability.tendsto_div_normSq_one_sub_sub_mul_resolventTransform_marchenkoPastur`: the
  Ledoit–Péché weight of `MP_y` tends to `1` at every `x > 0` of the closed bulk.

## References

* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*,
  2nd ed., Springer, 2010, §3.3.1.
* O. Ledoit, S. Péché, *Eigenvectors of some large sample covariance matrix ensembles*,
  Probab. Theory Related Fields 151 (2011), 233–264, Theorem 1.4 and equation (13).
-/

public section

noncomputable section

open MeasureTheory Complex ComplexConjugate Set Filter
open scoped NNReal Topology Real

namespace TauCeti.Probability

variable {y : ℝ≥0} {x : ℝ} {z : ℂ}

/-- On the closed bulk of `MP_y`, the discriminant `(x + y - 1)² - 4 y x` is nonpositive. -/
private lemma add_sub_one_sq_le_four_mul_mul
    (hx : x ∈ Icc ((1 - √(y : ℝ)) ^ 2) ((1 + √(y : ℝ)) ^ 2)) :
    (x + y - 1) ^ 2 ≤ 4 * y * x := by
  have h := add_sub_one_sq_sub_four_mul_mul_eq y x
  nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hx.1)]

/-- In the upper half-plane, comparing the quadratic equation of `m = m_{MP_y}` at `z` with the
real quadratic `y x w² + (x + y - 1) w + 1` at `x`, whose roots are `r` and `conj r` with
`Im r ≥ 0`, gives `|m(z) - r|² y x ≤ |z - x| |m(z)| (y |m(z)| + 1)`. -/
private lemma sq_norm_resolventTransform_marchenkoPastur_sub_mul_le (hz : 0 < z.im) {r : ℂ}
    (hre : 2 * y * x * r.re = 1 - y - x) (hnormSq : y * x * normSq r = 1) (hr : 0 ≤ r.im) :
    ‖resolventTransform (marchenkoPastur y) z - r‖ ^ 2 * (y * x) ≤
      ‖z - x‖ * (‖resolventTransform (marchenkoPastur y) z‖ *
        (y * ‖resolventTransform (marchenkoPastur y) z‖ + 1)) := by
  set m := resolventTransform (marchenkoPastur y) z
  have hx0 : 0 ≤ x := by
    by_contra! h
    nlinarith [mul_nonneg y.coe_nonneg (normSq_nonneg r)]
  have hmim : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hre' : (2 * y * x * r.re : ℂ) = 1 - y - x := by exact_mod_cast hre
  have hnormSq' : (y * x * normSq r : ℂ) = 1 := by exact_mod_cast hnormSq
  have hkey : (y * x : ℂ) * ((m - r) * (m - conj r)) = -((z - x) * (m * (y * m + 1))) := by
    linear_combination (y * x : ℂ) * sub_mul_sub_conj m r - m * hre' + hnormSq' +
      resolventTransform_marchenkoPastur_quadratic_eq_zero
        (notMem_image_ofReal_of_im_ne_zero hz.ne')
  have hnorm : y * x * (‖m - r‖ * ‖m - conj r‖) = ‖z - x‖ * (‖m‖ * ‖y * m + 1‖) := by
    have h := congrArg norm hkey
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg y.coe_nonneg,
      Real.norm_of_nonneg hx0] at h
    simpa only [mul_assoc] using h
  have hym : ‖(y : ℂ) * m + 1‖ ≤ y * ‖m‖ + 1 := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg y.coe_nonneg] using
      norm_add_le ((y : ℂ) * m) 1
  calc ‖m - r‖ ^ 2 * (y * x)
      ≤ y * x * (‖m - r‖ * ‖m - conj r‖) := by
        rw [mul_comm, sq]
        gcongr
        -- `m` and `r` lie in the closed upper half-plane, and `conj r` is the mirror image of `r`.
        simpa only [dist_eq_norm] using dist_le_dist_conj_of_im_nonneg hmim.le hr
    _ = ‖z - x‖ * (‖m‖ * ‖y * m + 1‖) := hnorm
    _ ≤ ‖z - x‖ * (‖m‖ * (y * ‖m‖ + 1)) := by gcongr

open Polynomial in
/-- Near a real point `x` with `y x ≠ 0`, Cauchy's root bound for the quadratic equation
`y z m² + (z + y - 1) m + 1 = 0` bounds the Marchenko–Pastur transform `m(z)` in the upper
half-plane. -/
private lemma exists_eventually_norm_resolventTransform_marchenkoPastur_le
    (hyx : (y : ℝ) * x ≠ 0) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝[{w | 0 < w.im}] (x : ℂ),
      ‖resolventTransform (marchenkoPastur y) z‖ ≤ M := by
  have hq : (C ((y : ℂ) * x) * X ^ 2 + C ((x : ℂ) + y - 1) * X + C 1).natDegree = 2 :=
    natDegree_quadratic (by exact_mod_cast hyx)
  refine eventually_norm_le_of_isRoot
    (p := fun z ↦ C ((y : ℂ) * z) * X ^ 2 + C (z + y - 1) * X + C 1)
    (ne_zero_of_natDegree_gt (n := 0) (by rw [hq]; norm_num)) (fun i hi ↦ ?_)
    (Eventually.of_forall fun _ ↦ by rw [hq]; exact natDegree_quadratic_le) ?_
  · -- The coefficients `1`, `z + y - 1` and `y z` are continuous in `z`.
    rw [hq] at hi
    interval_cases i <;> simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
      norm_num <;> exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) _)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination resolventTransform_marchenkoPastur_quadratic_eq_zero
      (notMem_image_ofReal_of_im_ne_zero (ne_of_gt hz))

/-- For `y > 0`, on the closed bulk `[(1 - √y)², (1 + √y)²]` of `MP_y`, at `x > 0`, the resolvent
transform `m(z)` tends, as `z → x` through the upper half-plane, to the root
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
  have hre : 2 * y * x * ((a : ℂ) + b * I).re = 1 - y - x := by
    simpa using mul_div_cancel₀ (1 - y - x : ℝ) (by positivity : 2 * (y : ℝ) * x ≠ 0)
  have hnormSq : y * x * normSq ((a : ℂ) + b * I) = 1 := by
    rw [normSq_add_mul_I]
    simp only [a, b]
    field_simp
    linear_combination hs
  have hb : 0 ≤ ((a : ℂ) + b * I).im := by
    simpa using div_nonneg (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2 * (y : ℝ) * x)
  obtain ⟨M, hM⟩ := exists_eventually_norm_resolventTransform_marchenkoPastur_le hyx.ne'
  have hbound : ∀ᶠ z in 𝓝[{w | 0 < w.im}] (x : ℂ),
      ‖resolventTransform (marchenkoPastur y) z - (a + b * I)‖ ^ 2 ≤
        ‖z - x‖ * (M * (y * M + 1)) / (y * x) := by
    filter_upwards [self_mem_nhdsWithin, hM] with z hz hm
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hm
    rw [le_div_iff₀ hyx]
    refine (sq_norm_resolventTransform_marchenkoPastur_sub_mul_le hz hre hnormSq hb).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm (by gcongr) (by positivity) hM0)
      (norm_nonneg _)
  have hlim : Tendsto (fun z : ℂ ↦ ‖z - x‖ * (M * (y * M + 1)) / (y * x))
      (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 0) := by
    simpa using (((tendsto_norm_sub_self (x : ℂ)).mul_const _).div_const ((y : ℝ) * x)).mono_left
      nhdsWithin_le_nhds
  have hsq := squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hbound hlim
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hroot
  exact tendsto_iff_norm_sub_tendsto_zero.2 hroot

/-- The vertical form of `tendsto_resolventTransform_marchenkoPastur_of_mem_Icc`: for `y > 0`, on
the closed bulk of `MP_y`, at `x > 0`, `m(x + i ε)` tends as `ε → 0⁺` to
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

/-- Stieltjes inversion at the boundary value: for `y > 0`, on the closed bulk of `MP_y`, at
`x > 0`, `π⁻¹ Im m(x + i ε)` tends as `ε → 0⁺` to the Marchenko–Pastur density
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

/-- An algebraic identity on the closed bulk of `MP_y`: with
`r = (1 - y - x) / (2 y x) + i √(4 y x - (x + y - 1)²) / (2 y x)`, `w = 1 - y - y x r` has
`|w|² = x`. For `y > 0` and `x > 0`, `r` is the boundary value of `m` at `x`
(`tendsto_resolventTransform_marchenkoPastur_of_mem_Icc`), so `w` is the boundary value of
`1 - y - y z m(z)`. When `y x = 0` the closed bulk forces `x + y = 1`, and under `t / 0 = 0` both
sides are `x² = x`; no boundary value is claimed there. -/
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
    have hn : normSq (1 - (y : ℂ)) = (1 - y) * (1 - y) := by
      simpa using normSq_ofReal (1 - (y : ℝ))
    simp only [hC, zero_mul, sub_zero, hn]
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
