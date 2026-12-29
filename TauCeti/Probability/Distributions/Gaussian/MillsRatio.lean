/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.Inequalities
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Hazard

/-!
# The Mills ratio and the hazard rate of the standard normal law

Write `Φ = cdf (gaussianReal 0 1)` and `φ = gaussianPDFReal 0 1` for the standard normal
distribution function and density. This file studies the *Mills ratio* `R = (1 − Φ)/φ` and its
reciprocal, the *hazard rate* `λ = φ/(1 − Φ)`, on the whole real line. Both denominators are
positive everywhere, so neither definition has a junk value.

Since `(1 − Φ)′ = −φ` and `φ′(x) = −x φ(x)`, the Mills ratio solves `R′(x) = x R(x) − 1`. A
comparison argument for this differential equation
(`TauCeti.Probability.lt_millsRatio_of_hasDerivAt`) turns a function `u` with
`x u − 1 − u′ < 0` into the lower bound `u < R`. With `u = (√(x² + 4) − x)/2` it gives
`R(x) > (√(x² + 4) − x)/2` on the whole line, the Birnbaum–Komatu bound, and with it
`R(x) > x/(1 + x²)`. Together with Gordon's bound `R(x) < 1/x` for `x > 0`, these are the
shape theorems below:

* the Mills ratio is strictly decreasing and strictly convex on `ℝ`;
* the hazard rate has derivative `λ(x)(λ(x) − x)`, which lies strictly between `0` and `1`;
* consequently `1 − Φ` and `Φ` are strictly log-concave on `ℝ`.

The sharper lower bound `λ(x) > (3x + √(x² + 8))/4` gives strict convexity of the hazard rate.

Gordon's bound only gives `1 − x R(x) > 0`. The rational upper bound
`x R(x) < (x² + 2)/(x² + 3)`, from DLMF 7.8.5 at `x/√2`, gives `1 − x R(x) > 1/(x² + 3)`, which
has the true order `1/x²` as `x → ∞`.

## Main declarations

* `TauCeti.Probability.millsRatio`, `TauCeti.Probability.gaussianHazard` — the Mills ratio and the
  hazard rate of the standard normal law.
* `TauCeti.Probability.hasDerivAt_millsRatio` — `R′(x) = x R(x) − 1`.
* `TauCeti.Probability.lt_millsRatio_of_hasDerivAt` — the comparison lemma for this equation.
* `TauCeti.Probability.sqrt_sq_add_four_sub_div_two_lt_millsRatio`,
  `TauCeti.Probability.div_one_add_sq_lt_millsRatio`, `TauCeti.Probability.mul_millsRatio_lt_one`
  — the strict bounds `(√(x² + 4) − x)/2 < R(x)` and `x/(1 + x²) < R(x)` for every real `x`, and
  `x R(x) < 1`.
* `TauCeti.Probability.two_div_sqrt_sq_add_four_add_mul_gaussianPDFReal_lt_one_sub_cdf` — the first
  bound as the tail bound `2 φ(x)/(√(x² + 4) + x) < 1 − Φ(x)` for every real `x`.
* `TauCeti.Probability.inv_one_add_le_millsRatio` — the bound `1/(1 + x) ≤ R(x)` for `x ≥ 0`.
* `TauCeti.Probability.exp_div_sqrt_two_mul_pi_le_one_sub_cdf` — the tail bound
  `exp (-r²/(2q))/√(2π) ≤ 1 − Φ(r)` for `0 < q < 1` and `r ≥ 2q/(1 − q)`.
* `TauCeti.Probability.mul_millsRatio_lt_sq_add_two_div_sq_add_three` — the sharper upper bound
  `x R(x) < (x² + 2)/(x² + 3)` for every real `x`.
* `TauCeti.Probability.strictAnti_millsRatio`, `TauCeti.Probability.strictConvexOn_millsRatio` —
  the Mills ratio is strictly decreasing and strictly convex.
* `TauCeti.Probability.three_mul_add_sqrt_sq_add_eight_div_four_lt_gaussianHazard` — the
  lower bound `(3x + √(x² + 8))/4 < λ(x)` (DLMF 7.8.4).
* `TauCeti.Probability.hasDerivAt_gaussianHazard`, `TauCeti.Probability.gaussianHazard_mul_sub_pos`,
  `TauCeti.Probability.gaussianHazard_mul_sub_lt_one` — `λ′ = λ(λ − x) ∈ (0, 1)`.
* `TauCeti.Probability.strictConvexOn_gaussianHazard` — the hazard rate is strictly convex.
* `TauCeti.Probability.strictConcaveOn_log_one_sub_cdf_gaussianReal`,
  `TauCeti.Probability.strictConcaveOn_log_cdf_gaussianReal` — strict log-concavity of `1 − Φ`
  and `Φ`.

## References

* L. Dümbgen, *Bounding standard Gaussian tail probabilities*, Technical Report 76, University of
  Bern, 2010, arXiv:1012.2063, inequalities (2) and (3) and identity (9).
* A. Gasull and F. Utzet, *Approximating Mills ratio*, J. Math. Anal. Appl. 420 (2014),
  1832–1853, Corollary 2(i) and Section 5.
* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, Lemma 3, for monotonicity of the scaled Mills ratio.
-/

public section

noncomputable section

open Filter Set Real ProbabilityTheory
open scoped Topology

namespace TauCeti.Probability

/-- The **Mills ratio** `R(x) = (1 − Φ(x))/φ(x)` of the standard normal law, where `Φ` and `φ`
are its distribution function and density. -/
def millsRatio (x : ℝ) : ℝ :=
  (1 - cdf (gaussianReal 0 1) x) / gaussianPDFReal 0 1 x

/-- The **hazard rate** `λ(x) = φ(x)/(1 − Φ(x))` of the standard normal law, the reciprocal of
the Mills ratio. -/
def gaussianHazard (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x / (1 - cdf (gaussianReal 0 1) x)

theorem millsRatio_def (x : ℝ) :
    millsRatio x = (1 - cdf (gaussianReal 0 1) x) / gaussianPDFReal 0 1 x := (rfl)

theorem gaussianHazard_def (x : ℝ) :
    gaussianHazard x = gaussianPDFReal 0 1 x / (1 - cdf (gaussianReal 0 1) x) := (rfl)

/-- Conversion from the standard normal Mills ratio to the error-function normalization. -/
theorem millsRatio_eq_mul_erfc (x : ℝ) :
    millsRatio x = √(2 * π) / 2 * exp ((x / √2) ^ 2) * TauCeti.Real.erfc (x / √2) := by
  rw [millsRatio_def, one_sub_cdf_gaussianReal_eq_erfc, gaussianPDFReal_zero_one,
    Real.div_sqrt_sq zero_le_two]
  simp only [div_mul_eq_div_mul_one_div, Real.exp_neg, div_inv_eq_mul, one_mul]
  ring

/-- The hazard rate is the reciprocal of the Mills ratio. -/
@[simp] theorem inv_millsRatio (x : ℝ) : (millsRatio x)⁻¹ = gaussianHazard x := by
  rw [millsRatio_def, gaussianHazard_def, inv_div]

/-- The Mills ratio is the reciprocal of the hazard rate. -/
@[simp] theorem inv_gaussianHazard (x : ℝ) : (gaussianHazard x)⁻¹ = millsRatio x := by
  rw [millsRatio_def, gaussianHazard_def, inv_div]

/-- The Mills ratio is positive. -/
theorem millsRatio_pos (x : ℝ) : 0 < millsRatio x :=
  div_pos (sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero x))
    (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- The hazard rate is positive. -/
theorem gaussianHazard_pos (x : ℝ) : 0 < gaussianHazard x := by
  rw [← inv_millsRatio]
  exact inv_pos.2 (millsRatio_pos x)

/-- The upper tail is the Mills ratio times the density: `1 − Φ(x) = R(x) φ(x)`. -/
theorem millsRatio_mul_gaussianPDFReal (x : ℝ) :
    millsRatio x * gaussianPDFReal 0 1 x = 1 - cdf (gaussianReal 0 1) x :=
  div_mul_cancel₀ _ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'

/-- The density is the hazard rate times the upper tail: `φ(x) = λ(x) (1 − Φ(x))`. -/
theorem gaussianHazard_mul_one_sub_cdf (x : ℝ) :
    gaussianHazard x * (1 - cdf (gaussianReal 0 1) x) = gaussianPDFReal 0 1 x :=
  div_mul_cancel₀ _ (sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero x)).ne'

/-- At the mode, `R(0) = √(π/2)`. -/
@[simp] theorem millsRatio_zero : millsRatio 0 = √(π / 2) := by
  have h : √(2 * π) = 2 * √(π / 2) := by
    rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [millsRatio_def, cdf_gaussianReal_self 0 one_ne_zero, gaussianPDFReal_zero_one, h]
  have : 0 < √(π / 2) := by positivity
  norm_num
  field_simp

/-- At the mode, `λ(0) = 1/√(π/2)`. -/
@[simp] theorem gaussianHazard_zero : gaussianHazard 0 = (√(π / 2))⁻¹ := by
  rw [← inv_millsRatio, millsRatio_zero]

/-- The product of the standard normal CDF and the Mills ratio is at most `√(2π)/4`,
with equality at zero. -/
theorem cdf_mul_millsRatio_le_sqrt_two_mul_pi_div_four (x : ℝ) :
    cdf (gaussianReal 0 1) x * millsRatio x ≤ √(2 * π) / 4 := by
  have h := cdf_gaussianReal_mul_one_sub_cdf_le_exp_div_four x
  rw [← millsRatio_mul_gaussianPDFReal, neg_div,
    exp_neg_sq_div_two_eq_mul_gaussianPDFReal] at h
  apply le_of_mul_le_mul_right _ (gaussianPDFReal_pos 0 1 x one_ne_zero)
  linarith only [h]

/-- The squared product of the standard normal CDF and the Mills ratio is at most `π/8`. -/
theorem sq_cdf_mul_millsRatio_le_pi_div_eight (x : ℝ) :
    (cdf (gaussianReal 0 1) x * millsRatio x) ^ 2 ≤ π / 8 := by
  refine (pow_le_pow_left₀ (mul_nonneg (cdf_nonneg _ _) (millsRatio_pos x).le)
    (cdf_mul_millsRatio_le_sqrt_two_mul_pi_div_four x) 2).trans_eq ?_
  rw [div_pow, sq_sqrt (by positivity)]
  ring

/-- The Mills ratio solves `R′(x) = x R(x) − 1`. -/
theorem hasDerivAt_millsRatio (x : ℝ) : HasDerivAt millsRatio (x * millsRatio x - 1) x := by
  have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hfun : millsRatio = (fun y ↦ 1 - cdf (gaussianReal 0 1) y) / gaussianPDFReal 0 1 :=
    funext fun y ↦ by rw [millsRatio_def, Pi.div_apply]
  have h : HasDerivAt millsRatio _ x := hfun ▸
    ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1).div
      (hasDerivAt_gaussianPDFReal 0 1 x) hφ.ne'
  convert h using 1
  rw [millsRatio_def, sub_zero, NNReal.coe_one, div_one]
  field_simp
  ring

/-- **Gordon's bound** on the whole line: `x R(x) < 1` for every real `x`. For `x > 0` this is
`TauCeti.Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div`; for `x ≤ 0` the left side
is nonpositive. -/
theorem mul_millsRatio_lt_one (x : ℝ) : x * millsRatio x < 1 := by
  rcases le_or_gt x 0 with hx | hx
  · linarith [mul_nonpos_of_nonpos_of_nonneg hx (millsRatio_pos x).le]
  have h := one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div hx
  rw [← millsRatio_mul_gaussianPDFReal, lt_div_iff₀ hx] at h
  have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
  nlinarith

/-- The rational upper bound `x R(x) < (x² + 2)/(x² + 3)` for every real `x`, that is,
`1 − x R(x) > 1/(x² + 3)`. For `x > 0` this is the third and fourth inequalities of DLMF 7.8.5
(`TauCeti.Real.mul_millsRatio_bounds`) at `x/√2`, since `R(x)` is `√2` times the Mills ratio of
`erfc` at `x/√2`; for `x ≤ 0` the left side is nonpositive. -/
theorem mul_millsRatio_lt_sq_add_two_div_sq_add_three (x : ℝ) :
    x * millsRatio x < (x ^ 2 + 2) / (x ^ 2 + 3) := by
  rcases le_or_gt x 0 with hx | hx
  · have h0 : 0 < (x ^ 2 + 2) / (x ^ 2 + 3) := by positivity
    linarith [mul_nonpos_of_nonpos_of_nonneg hx (millsRatio_pos x).le]
  have hy : 0 ≤ x / √2 := by positivity
  have h := (Real.mul_millsRatio_bounds hy).2.2.1.trans (Real.mul_millsRatio_bounds hy).2.2.2
  have hsq : (x / √2) ^ 2 = x ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hR : x * millsRatio x =
      2 * (x / √2 * (√π / 2 * Real.exp (x ^ 2 / 2) * Real.erfc (x / √2))) := by
    rw [millsRatio_def, one_sub_cdf_gaussianReal_eq_erfc, gaussianPDFReal_zero_one,
      Real.sqrt_mul zero_le_two, Real.exp_neg]
    field_simp
    linear_combination Real.erfc (x / √2) * h2
  rw [hsq] at h
  rw [hR]
  calc _ < 2 * ((x ^ 2 / 2 + 1) / (2 * (x ^ 2 / 2) + 3)) := by linarith
    _ = (x ^ 2 + 2) / (x ^ 2 + 3) := by field_simp

/-- **Comparison lemma for the Mills ratio.** Let `u` be continuous on `[x, ∞)`, have derivative
`u′` on `(x, ∞)`, be bounded above on `[x, ∞)`, and satisfy `y u(y) − 1 − u′(y) < 0` for
`y > x`, that is, let `u` be a strict subsolution of `R′ = y R − 1` on `(x, ∞)`. Then
`u(x) < R(x)`. -/
theorem lt_millsRatio_of_hasDerivAt {u u' : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousOn u (Ici x)) (hu : ∀ y ∈ Ioi x, HasDerivAt u (u' y) y)
    (hu' : ∀ y ∈ Ioi x, y * u y - 1 - u' y < 0)
    (hbdd : BddAbove (u '' Ici x)) : u x < millsRatio x := by
  -- `g(y) = (R(y) − u(y)) e^{−y²/2}` has derivative `e^{−y²/2} (y u(y) − 1 − u′(y)) < 0`, because
  -- the terms in `R` cancel by `R′ = y R − 1`, and `g` has no negative limit points at `∞`.
  obtain ⟨C, hC⟩ := hbdd
  have hC' : ∀ y ∈ Ici x, u y ≤ C := fun y hy ↦ hC (mem_image_of_mem u hy)
  -- `g y = √(2π) (1 − Φ(y)) − u(y) e^{−y²/2}`, which is `(R(y) − u(y)) e^{−y²/2}`.
  set e : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2)) with he
  set g : ℝ → ℝ := fun y ↦ √(2 * π) * (1 - cdf (gaussianReal 0 1) y) - u y * e y with hg
  have he' (y : ℝ) : HasDerivAt e (-y * e y) y := by
    simpa only [he, mul_comm] using TauCeti.hasDerivAt_exp_neg_sq_div_two y
  have hg' : ∀ y ∈ Ioi x, HasDerivAt g (e y * (y * u y - 1 - u' y)) y := by
    intro y hy
    convert ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero y).const_sub 1).const_mul (√(2 * π)) |>.sub
      ((hu y hy).mul (he' y)) using 1
    simp only [he, exp_neg_sq_div_two_eq_mul_gaussianPDFReal]
    ring
  have hanti : StrictAntiOn g (Ici x) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x) (fun y hy ↦
      ((((hasDerivAt_cdf_gaussianReal 0 one_ne_zero y).const_sub 1).const_mul
        (√(2 * π))).continuousAt.continuousWithinAt.sub
        ((hc y hy).mul (he' y).continuousAt.continuousWithinAt)))
      fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hg' y hy).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hu' y hy)
  -- `g` is bounded below by `√(2π) (1 − Φ(y)) − C e^{−y²/2}`, which tends to `0`.
  have hlim : Tendsto (fun y ↦ √(2 * π) * (1 - cdf (gaussianReal 0 1) y) - C * e y) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun y ↦ 1 - cdf (gaussianReal 0 1) y) atTop (𝓝 0) := by
      simpa using (tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1
    have h2 : Tendsto e atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos))
    simpa using (h1.const_mul (√(2 * π))).sub (h2.const_mul C)
  have hx1 : 0 ≤ g (x + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    have hyx : y ∈ Ici x := by simp only [mem_Ici]; linarith
    refine le_trans ?_ (hanti.antitoneOn (by simp : x + 1 ∈ Ici x) hyx hy)
    simp only [hg]
    nlinarith [hC' y hyx, Real.exp_pos (-(y ^ 2 / 2))]
  have hgx : 0 < g x := lt_of_le_of_lt hx1
    (hanti (mem_Ici.2 le_rfl) (by simp : x + 1 ∈ Ici x) (by linarith))
  -- Convert back: `g x = (R(x) − u(x)) e^{−x²/2}`.
  have hgR : g x = (millsRatio x - u x) * e x := by
    simp only [hg, he, exp_neg_sq_div_two_eq_mul_gaussianPDFReal, ← millsRatio_mul_gaussianPDFReal]
    ring
  rw [hgR] at hgx
  linarith [(pos_and_pos_or_neg_and_neg_of_mul_pos hgx).resolve_right
    (fun h ↦ (Real.exp_pos _).not_gt h.2) |>.1]

/-- The algebraic core of the lower bounds: `y (y² + 3) < √(y² + 4) (1 + y²)` for every real
`y`; the squares of the two sides differ by `4`. -/
private theorem mul_sq_add_three_lt_sqrt_mul (y : ℝ) :
    y * (y ^ 2 + 3) < √(y ^ 2 + 4) * (1 + y ^ 2) := by
  have hs : 0 < √(y ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rcases le_or_gt y 0 with hy | hy
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hy (by positivity : (0 : ℝ) ≤ y ^ 2 + 3)]
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, hs2]
    nlinarith [pow_pos hy 2]

/-- **The Birnbaum–Komatu bound** on the whole line: `(√(x² + 4) − x)/2 < R(x)` for every real
`x`. For `x ≥ 0` it is the normal-law form of DLMF 7.8.2 (`TauCeti.Real.millsRatio_bounds`). -/
theorem sqrt_sq_add_four_sub_div_two_lt_millsRatio (x : ℝ) :
    (√(x ^ 2 + 4) - x) / 2 < millsRatio x := by
  set s : ℝ → ℝ := fun y ↦ √(y ^ 2 + 4)
  have hs (y : ℝ) : 0 < s y := Real.sqrt_pos.2 (by positivity)
  have hs2 (y : ℝ) : s y ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hds (y : ℝ) : HasDerivAt s (y / s y) y :=
    Real.hasDerivAt_sqrt_sq_add (p := 4) y (by positivity)
  refine lt_millsRatio_of_hasDerivAt (u := fun y ↦ (s y - y) / 2) (u' := fun y ↦ (y / s y - 1) / 2)
    (fun y _ ↦ (((hds y).sub (hasDerivAt_id y)).div_const 2).continuousAt.continuousWithinAt)
    (fun y _ ↦ ((hds y).sub (hasDerivAt_id y)).div_const 2) (fun y _ ↦ ?_) ⟨|x| + 1, ?_⟩
  · -- `y u − 1 − u′ = (y (y² + 3) − s (1 + y²)) / (2 s)`.
    have key := mul_sq_add_three_lt_sqrt_mul y
    have hsy0 := (hs y).ne'
    have h : y * ((s y - y) / 2) - 1 - (y / s y - 1) / 2 =
        (y * (y ^ 2 + 3) - s y * (1 + y ^ 2)) / (2 * s y) := by
      field_simp
      linear_combination y * hs2 y
    rw [h]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith [hs y])
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    have hsy : s y ≤ |y| + 2 := by
      have h4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have h := Real.sqrt_add_le_add_sqrt (y ^ 2) 4
      rwa [Real.sqrt_sq_eq_abs, h4] at h
    simp only [mem_Ici] at hy
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hsy
      linarith [abs_nonneg x]
    · rw [abs_of_nonpos h0] at hsy
      linarith [neg_le_abs x]

/-- **The Birnbaum–Komatu tail bound**, with the difference of square root and argument
rationalized: `2 φ(x)/(√(x² + 4) + x) < 1 − Φ(x)` for every real `x`. -/
theorem two_div_sqrt_sq_add_four_add_mul_gaussianPDFReal_lt_one_sub_cdf (x : ℝ) :
    2 / (√(x ^ 2 + 4) + x) * gaussianPDFReal 0 1 x < 1 - cdf (gaussianReal 0 1) x := by
  have hpos : 0 < √(x ^ 2 + 4) + x := by
    simpa only [add_comm] using Real.add_sqrt_sq_add_pos (p := 4) (by norm_num) x
  have hs : √(x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have h : 2 / (√(x ^ 2 + 4) + x) = (√(x ^ 2 + 4) - x) / 2 := by
    rw [div_eq_div_iff hpos.ne' two_ne_zero]
    linear_combination -hs
  rw [h, ← millsRatio_mul_gaussianPDFReal]
  exact mul_lt_mul_of_pos_right (sqrt_sq_add_four_sub_div_two_lt_millsRatio x)
    (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- The strict lower bound `x/(1 + x²) < R(x)` for every real `x`; Tau Ceti's
`TauCeti.Probability.mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf` is its non-strict form. -/
theorem div_one_add_sq_lt_millsRatio (x : ℝ) : x / (1 + x ^ 2) < millsRatio x := by
  refine lt_of_le_of_lt ?_ (sqrt_sq_add_four_sub_div_two_lt_millsRatio x)
  rw [div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [mul_sq_add_three_lt_sqrt_mul x]

/-- The lower bound `1 / (1 + x) ≤ R(x)` for `x ≥ 0`. -/
theorem inv_one_add_le_millsRatio {x : ℝ} (hx : 0 ≤ x) : (1 + x)⁻¹ ≤ millsRatio x := by
  refine le_trans ?_ (sqrt_sq_add_four_sub_div_two_lt_millsRatio x).le
  have h : x + 2 * (1 + x)⁻¹ ≤ √(x ^ 2 + 4) := by
    refine le_sqrt_of_sq_le ?_
    have h1 : (1 + x)⁻¹ * (1 + x) = 1 := inv_mul_cancel₀ (by positivity)
    have : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have : 0 ≤ (1 + x)⁻¹ := by positivity
    nlinarith
  linarith

/-- **A lower bound for the standard normal tail without a polynomial factor.** For `0 < q < 1` and
`r ≥ 2q / (1 - q)`, `exp (-r² / (2q)) / √(2π) ≤ 1 − Φ(r)`. -/
theorem exp_div_sqrt_two_mul_pi_le_one_sub_cdf {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr : 2 * q / (1 - q) ≤ r) :
    exp (-r ^ 2 / (2 * q)) / √(2 * π) ≤ 1 - cdf (gaussianReal 0 1) r := by
  have hq : 0 < 1 - q := sub_pos.2 hq1
  have hr0 : 0 < r := (by positivity : 0 < 2 * q / (1 - q)).trans_le hr
  -- `R(r) ≥ exp (-r)` absorbs the change of the exponent from `r² / (2q)` to `r² / 2`.
  have hR : exp (-r) ≤ millsRatio r := by
    refine le_trans ?_ (inv_one_add_le_millsRatio hr0.le)
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp r])
  have hexp : exp (-r ^ 2 / (2 * q)) ≤ exp (-r) * exp (-(r ^ 2 / 2)) := by
    rw [← exp_add, exp_le_exp, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hq] at hr
    nlinarith
  rw [← millsRatio_mul_gaussianPDFReal, gaussianPDFReal_zero_one]
  calc exp (-r ^ 2 / (2 * q)) / √(2 * π) ≤ exp (-r) * exp (-(r ^ 2 / 2)) / √(2 * π) := by gcongr
    _ = exp (-r) * (exp (-(r ^ 2 / 2)) / √(2 * π)) := by ring
    _ ≤ millsRatio r * (exp (-(r ^ 2 / 2)) / √(2 * π)) := by gcongr
    _ = _ := by ring

/-- The Mills ratio of the standard normal law is strictly decreasing on `ℝ`. -/
theorem strictAnti_millsRatio : StrictAnti millsRatio :=
  strictAnti_of_hasDerivAt_neg hasDerivAt_millsRatio fun x ↦ by
    linarith [mul_millsRatio_lt_one x]

/-- The scaled Mills ratio `x R(x)` is strictly increasing on the whole real line. -/
theorem strictMono_mul_millsRatio : StrictMono fun x ↦ x * millsRatio x := by
  refine strictMono_of_hasDerivAt_pos
    (fun x ↦ (hasDerivAt_id x).mul (hasDerivAt_millsRatio x)) fun x ↦ ?_
  have h := div_one_add_sq_lt_millsRatio x
  rw [div_lt_iff₀ (by positivity)] at h
  dsimp only [id]
  nlinarith

/-- The Mills ratio of the standard normal law is strictly convex on `ℝ`; its second derivative
`(1 + x²) R(x) − x` is positive. -/
theorem strictConvexOn_millsRatio : StrictConvexOn ℝ univ millsRatio := by
  have hderiv : deriv millsRatio = fun x ↦ x * millsRatio x - 1 :=
    funext fun x ↦ (hasDerivAt_millsRatio x).deriv
  refine StrictMono.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_millsRatio x).continuousAt) ?_
  rw [hderiv]
  exact fun a b hab ↦ sub_lt_sub_right (strictMono_mul_millsRatio hab) 1

/-- The hazard rate of the standard normal law has derivative `λ(x)(λ(x) − x)`. -/
theorem hasDerivAt_gaussianHazard (x : ℝ) :
    HasDerivAt gaussianHazard (gaussianHazard x * (gaussianHazard x - x)) x := by
  have hR := millsRatio_pos x
  have h := (hasDerivAt_millsRatio x).inv hR.ne'
  have hfun : millsRatio⁻¹ = gaussianHazard := funext inv_millsRatio
  rw [hfun] at h
  convert h using 1
  rw [← inv_millsRatio]
  field_simp
  ring

/-- The hazard rate exceeds its argument: `x < λ(x)`, so that `λ′(x) = λ(x)(λ(x) − x) > 0`. -/
theorem lt_gaussianHazard (x : ℝ) : x < gaussianHazard x := by
  have hR := millsRatio_pos x
  rw [← inv_millsRatio, ← one_div, lt_div_iff₀ hR]
  linarith [mul_millsRatio_lt_one x]

/-- **DLMF 7.8.4** in standard normal normalization: the hazard rate exceeds
`(3x + √(x² + 8))/4` on the whole real line. -/
theorem three_mul_add_sqrt_sq_add_eight_div_four_lt_gaussianHazard (x : ℝ) :
    (3 * x + √(x ^ 2 + 8)) / 4 < gaussianHazard x := by
  rcases le_or_gt x (-1) with hx | hx
  · have hs : √(x ^ 2 + 8) ≤ -3 * x := by
      refine sqrt_le_iff.2 ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (x + 1)]
    linarith [gaussianHazard_pos x]
  have hscale : √(x ^ 2 + 8) = √2 * √((x / √2) ^ 2 + 4) := by
    rw [← sqrt_mul zero_le_two]
    congr 1
    rw [div_pow, sq_sqrt zero_le_two]
    ring
  have hb := Real.millsRatio_lt_two_div (x := x / √2)
    (by rw [lt_div_iff₀ (sqrt_pos.2 zero_lt_two)]
        nlinarith [sq_sqrt zero_le_two])
  have hden : 0 < 3 * (x / √2) + √((x / √2) ^ 2 + 4) := by
    have hp : 0 < √π / 2 * exp ((x / √2) ^ 2) * TauCeti.Real.erfc (x / √2) :=
      mul_pos (by positivity) (TauCeti.Real.erfc_pos _)
    exact (div_pos_iff_of_pos_left zero_lt_two).1 (hp.trans hb)
  rw [lt_div_iff₀ hden] at hb
  have hr : millsRatio x * (3 * x + √(x ^ 2 + 8)) < 4 := by
    have he : millsRatio x = √2 * (√π / 2 * exp ((x / √2) ^ 2) *
        TauCeti.Real.erfc (x / √2)) := by
      rw [millsRatio_eq_mul_erfc, sqrt_mul zero_le_two]
      ring
    have hsum : 3 * x + √(x ^ 2 + 8) = √2 * (3 * (x / √2) +
        √((x / √2) ^ 2 + 4)) := by
      rw [hscale]
      field_simp
    rw [he, hsum, mul_mul_mul_comm, ← pow_two, sq_sqrt zero_le_two]
    linarith
  have hinv : millsRatio x * gaussianHazard x = 1 := by
    rw [← inv_millsRatio, mul_inv_cancel₀ (millsRatio_pos x).ne']
  have hh := mul_lt_mul_of_pos_right hr (gaussianHazard_pos x)
  rw [mul_right_comm, hinv, one_mul] at hh
  linarith

/-- The derivative `λ(x)(λ(x) − x)` of the hazard rate is positive. -/
theorem gaussianHazard_mul_sub_pos (x : ℝ) : 0 < gaussianHazard x * (gaussianHazard x - x) :=
  mul_pos (gaussianHazard_pos x) (sub_pos.2 (lt_gaussianHazard x))

/-- The derivative `λ(x)(λ(x) − x)` of the hazard rate is less than `1`. With `r = R(x)` this is
`r² + x r − 1 > 0`, that is, `r` exceeds the positive root `(√(x² + 4) − x)/2`. -/
theorem gaussianHazard_mul_sub_lt_one (x : ℝ) :
    gaussianHazard x * (gaussianHazard x - x) < 1 := by
  have hR := millsRatio_pos x
  have hlow := sqrt_sq_add_four_sub_div_two_lt_millsRatio x
  have hs2 : √(x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hsx' : -x < √(x ^ 2 + 4) := by linarith [Real.add_sqrt_sq_add_pos (p := 4) (by norm_num) x]
  -- `r² + x r − 1 = (r − a)(r + a + x)` with `a = (√(x² + 4) − x)/2`.
  have hpos : 0 < millsRatio x ^ 2 + x * millsRatio x - 1 := by
    have : millsRatio x ^ 2 + x * millsRatio x - 1 =
        (millsRatio x - (√(x ^ 2 + 4) - x) / 2) * (millsRatio x + (√(x ^ 2 + 4) + x) / 2) := by
      linear_combination (1 / 4 : ℝ) * hs2
    rw [this]
    exact mul_pos (by linarith) (by linarith)
  have h : (millsRatio x)⁻¹ * ((millsRatio x)⁻¹ - x) =
      (1 - x * millsRatio x) / millsRatio x ^ 2 := by
    field_simp
  rw [← inv_millsRatio, h, div_lt_one (by positivity)]
  linarith

/-- The hazard rate of the standard normal law is strictly increasing. -/
theorem strictMono_gaussianHazard : StrictMono gaussianHazard :=
  strictMono_of_hasDerivAt_pos hasDerivAt_gaussianHazard gaussianHazard_mul_sub_pos

/-- The hazard rate of the standard normal law is strictly convex on `ℝ`: its second derivative is
`λ(x)(2λ(x)² − 3xλ(x) + x² − 1)`, and the second factor is positive because `λ(x)` exceeds its
larger root `(3x + √(x² + 8))/4`. -/
theorem strictConvexOn_gaussianHazard : StrictConvexOn ℝ univ gaussianHazard := by
  refine StrictMono.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_gaussianHazard x).continuousAt) ?_
  rw [funext fun x ↦ (hasDerivAt_gaussianHazard x).deriv]
  refine strictMono_of_hasDerivAt_pos (fun x ↦ (hasDerivAt_gaussianHazard x).fun_mul
    ((hasDerivAt_gaussianHazard x).sub (hasDerivAt_id' x))) fun x ↦ ?_
  have h1 := three_mul_add_sqrt_sq_add_eight_div_four_lt_gaussianHazard x
  have h2 : √(x ^ 2 + 8) ^ 2 = x ^ 2 + 8 := sq_sqrt (by positivity)
  have h3 : 0 < 2 * gaussianHazard x ^ 2 - 3 * x * gaussianHazard x + x ^ 2 - 1 := by
    nlinarith [sqrt_nonneg (x ^ 2 + 8)]
  linear_combination mul_pos (gaussianHazard_pos x) h3

/-- The standard normal upper tail `1 − Φ` is strictly log-concave on `ℝ`: the derivative of
`log (1 − Φ)` is `−λ`, which is strictly decreasing. -/
theorem strictConcaveOn_log_one_sub_cdf_gaussianReal :
    StrictConcaveOn ℝ univ fun x ↦ Real.log (1 - cdf (gaussianReal 0 1) x) := by
  have h (x : ℝ) : HasDerivAt (fun x ↦ Real.log (1 - cdf (gaussianReal 0 1) x))
      (-gaussianHazard x) x := by
    simpa [gaussianHazard_def] using (hasDerivAt_neg_log_one_sub_cdf
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
      (cdf_gaussianReal_lt_one 0 one_ne_zero x)).fun_neg
  refine StrictAnti.strictConcaveOn_univ_of_deriv
    (continuous_iff_continuousAt.2 fun x ↦ (h x).continuousAt) ?_
  rw [funext fun x ↦ (h x).deriv]
  exact fun a b hab ↦ neg_lt_neg (strictMono_gaussianHazard hab)

/-- The standard normal distribution function `Φ` is strictly log-concave on `ℝ`: the derivative
of `log Φ` is `φ(x)/Φ(x) = λ(−x)`, which is strictly decreasing. -/
theorem strictConcaveOn_log_cdf_gaussianReal :
    StrictConcaveOn ℝ univ fun x ↦ Real.log (cdf (gaussianReal 0 1) x) := by
  have h (x : ℝ) : HasDerivAt (fun x ↦ Real.log (cdf (gaussianReal 0 1) x))
      (gaussianHazard (-x)) x := by
    have hΦ := cdf_gaussianReal_pos 0 one_ne_zero x
    convert (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).log hΦ.ne' using 1
    rw [gaussianHazard_def, cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_neg,
      sub_sub_cancel]
  refine StrictAnti.strictConcaveOn_univ_of_deriv
    (continuous_iff_continuousAt.2 fun x ↦ (h x).continuousAt) ?_
  rw [funext fun x ↦ (h x).deriv]
  exact strictMono_gaussianHazard.comp_strictAnti fun a b hab ↦ neg_lt_neg hab

end TauCeti.Probability
