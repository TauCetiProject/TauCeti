/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Polygamma

import TauCeti.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.NumberTheory.LSeries.RiemannZeta.BernoulliKernel

/-!
# Mortici's estimate for the digamma function plus a logarithm

For every real x > 0, this file proves strict lower and upper bounds for
ψ(x + 1) + log (exp (1 / (x + 1)) - 1). At a positive integer n, where ψ(n + 1) = H_n - γ,
the same bounds hold for H_n - γ + log (exp (1 / (n + 1)) - 1).

## Main results

* TauCeti.mortici_digamma_log_estimate: Mortici's estimate for the real digamma function.
* TauCeti.mortici_harmonic_log_estimate: its specialization to harmonic numbers.

## References

* C. Mortici, On a sum of the psi function with a logarithm, Hacettepe Journal of Mathematics
  and Statistics 40 (6) (2011), 775–780, Theorem 1.1.
* H. Alzer, On some inequalities for the gamma and psi functions (1997), Theorem 8.
-/

public section

open Filter Topology

namespace TauCeti

private noncomputable def w2 (z : ℝ) : ℝ := 1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720

private noncomputable def w3 (z : ℝ) : ℝ := w2 z + z ^ 6 / 30240

private noncomputable def p2 (x : ℝ) : ℝ :=
  720 * x ^ 4 + 2520 * x ^ 3 + 3300 * x ^ 2 + 1920 * x + 419

private noncomputable def p3 (x : ℝ) : ℝ :=
  30240 * x ^ 6 + 166320 * x ^ 5 + 380520 * x ^ 4 + 463680 * x ^ 3 +
    317478 * x ^ 2 + 115836 * x + 17599

private theorem w2_eq {x : ℝ} (hx : x ≠ -1) :
    w2 (1 / (x + 1)) = p2 x / (720 * (x + 1) ^ 4) := by
  have h : x + 1 ≠ 0 := fun h => hx (by linarith)
  unfold w2 p2
  field_simp [h]
  ring

private theorem w3_eq {x : ℝ} (hx : x ≠ -1) :
    w3 (1 / (x + 1)) = p3 x / (30240 * (x + 1) ^ 6) := by
  have h : x + 1 ≠ 0 := fun h => hx (by linarith)
  unfold w3 w2 p3
  field_simp [h]
  ring

private theorem w2_pos {x : ℝ} (hx : 0 < x) : 0 < w2 (1 / (x + 1)) := by
  rw [w2_eq (by linarith : x ≠ -1)]
  unfold p2
  positivity

private theorem w3_pos (z : ℝ) : 0 < w3 z := by
  have h1 : 0 ≤ (2079 / 30240 : ℝ) * (z - 30240 / (4 * 2079)) ^ 2 := by positivity
  have h2 : 0 ≤ z ^ 2 * (z ^ 2 - 21) ^ 2 / 30240 := by positivity
  have h : w3 z = (2079 / 30240 : ℝ) * (z - 30240 / (4 * 2079)) ^ 2 +
      (1 - 30240 / (16 * 2079)) + z ^ 2 * (z ^ 2 - 21) ^ 2 / 30240 := by
    unfold w3 w2
    ring
  rw [h]
  linarith

private noncomputable def bracketLower (x : ℝ) : ℝ :=
  -1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) + 1 / (120 * (x + 1) ^ 4) -
    1 / (252 * (x + 1) ^ 6) - Real.log (w3 (1 / (x + 1)))

private noncomputable def bracketUpper (x : ℝ) : ℝ :=
  -1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) + 1 / (120 * (x + 1) ^ 4) -
    Real.log (w2 (1 / (x + 1)))

private noncomputable def lowerBound (x : ℝ) : ℝ :=
  -1 / (24 * x ^ 2) + 1 / (12 * x ^ 3) - 337 / (2880 * x ^ 4)

private noncomputable def upperBound (x : ℝ) : ℝ :=
  lowerBound x + 97 / (720 * x ^ 5)

private theorem logarithmic_bracket {x : ℝ} (hx : 0 < x) :
    bracketLower x < Real.digamma (x + 1) + Real.log (Real.exp (1 / (x + 1)) - 1) ∧
      Real.digamma (x + 1) + Real.log (Real.exp (1 / (x + 1)) - 1) < bracketUpper x := by
  set zz : ℝ := 1 / (x + 1) with hzdef
  have hx1 : 0 < x + 1 := by positivity
  have hz : 0 < zz := by positivity
  have he : 0 < Real.exp zz - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hz)
  have h2 : w2 zz < bernoulliKernel zz := one_sub_div_add_sq_sub_lt_bernoulliKernel hz.ne'
  have h3 : bernoulliKernel zz < w3 zz := bernoulliKernel_lt_one_sub_div_add_sq_sub_add hz.ne'
  have hq : 0 < bernoulliKernel zz := bernoulliKernel_pos zz
  have l2 := Real.log_lt_log (w2_pos hx) h2
  have l3 := Real.log_lt_log hq h3
  have hmid : Real.log (bernoulliKernel zz) =
      -Real.log (x + 1) - Real.log (Real.exp zz - 1) := by
    rw [bernoulliKernel_of_ne_zero hz.ne', Real.log_div hz.ne' he.ne', hzdef, one_div,
      Real.log_inv]
  have hd1 := log_sub_inv_two_mul_sub_add_sub_lt_digamma hx1
  have hd2 := digamma_lt_log_sub_inv_two_mul_sub_add hx1
  have eneg : -1 / (2 * (x + 1)) = -(1 / (2 * (x + 1))) := by ring
  unfold bracketLower bracketUpper
  rw [← hzdef]
  constructor <;> linarith [eneg]

private theorem hasDerivAt_rational_combination (e q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t =>
        ((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) + 1 / (120 * (t + 1) ^ 4) +
          e / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          q / (720 * t ^ 5)))
      ((1 / (2 * (x + 1) ^ 2) + 1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5) -
          e / (42 * (x + 1) ^ 7)) -
        (1 / (12 * x ^ 3) - 1 / (4 * x ^ 4) + 337 / (720 * x ^ 5) -
          5 * q / (720 * x ^ 6))) x := by
  have der (c d : ℝ) (n : ℕ) {u : ℝ → ℝ} {u' : ℝ}
      (hu : HasDerivAt u u' x) (hu0 : u x ≠ 0) :
      HasDerivAt (fun t => c / (d * u t ^ n)) (-(c * n * u') / (d * u x ^ (n + 1))) x := by
    refine ((hu.const_div_pow hu0 (c / d) n).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  have hy : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id' x).add_const 1
  have u0 := der (-1) 2 1 hy (by positivity)
  have u1 := der (-1) 12 2 hy (by positivity)
  have u2 := der 1 120 4 hy (by positivity)
  have u3 := der e 252 6 hy (by positivity)
  have a0 := der (-1) 24 2 (hasDerivAt_id' x) (by positivity)
  have a1 := der 1 12 3 (hasDerivAt_id' x) (by positivity)
  have a2 := der (-337) 2880 4 (hasDerivAt_id' x) (by positivity)
  have a3 := der q 720 5 (hasDerivAt_id' x) (by positivity)
  have h := ((((u0.fun_add u1).fun_add u2).fun_add u3).fun_sub
    (((a0.fun_add a1).fun_add a2).fun_add a3))
  have heq :
      (fun t : ℝ =>
        ((-1) / (2 * (t + 1) ^ 1) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + e / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          q / (720 * t ^ 5))) =
      (fun t : ℝ =>
        ((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + e / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          q / (720 * t ^ 5))) := by
    simp only [pow_one]
  rw [← heq]
  refine h.congr_deriv ?_
  field_simp
  ring

private theorem hasDerivAt_rational_combination_sub_log {w : ℝ → ℝ} {w' e q x : ℝ}
    (hx : 0 < x) (hw : HasDerivAt w w' (1 / (x + 1))) (hpos : 0 < w (1 / (x + 1))) :
    HasDerivAt
      (fun t =>
        (((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + e / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          q / (720 * t ^ 5))) - Real.log (w (1 / (t + 1))))
      (((1 / (2 * (x + 1) ^ 2) + 1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5) -
          e / (42 * (x + 1) ^ 7)) -
        (1 / (12 * x ^ 3) - 1 / (4 * x ^ 4) + 337 / (720 * x ^ 5) -
          5 * q / (720 * x ^ 6))) - (w' * (-1 / (x + 1) ^ 2)) / w (1 / (x + 1))) x := by
  have hz : HasDerivAt (fun t : ℝ => 1 / (t + 1)) (-1 / (x + 1) ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).add_const (1 : ℝ))
      (by positivity)).congr_deriv (by ring)
  have hc : HasDerivAt (fun t => w (1 / (t + 1))) (w' * (-1 / (x + 1) ^ 2)) x :=
    HasDerivAt.comp (h₂ := w) x hw hz
  exact (hasDerivAt_rational_combination e q hx).fun_sub (hc.log hpos.ne')

private theorem bracketUpper_derivative_identity {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (x + 1) ^ 2) + 1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5)) -
      (((-1 / 2 + (1 / (x + 1)) / 6 - (1 / (x + 1)) ^ 3 / 180) * (-1 / (x + 1) ^ 2)) / w2 (1 / (x +
          1))) -
      (1 / (12 * x ^ 3) - 1 / (4 * x ^ 4) + 337 / (720 * x ^ 5) - 97 / (144 * x ^ 6)) =
    (203215 + 1806072 * x + 7011015 * x ^ 2 + 15507080 * x ^ 3 + 21336405 * x ^ 4 +
    18654360 * x ^ 5 + 10086181 * x ^ 6 + 3068760 * x ^ 7 + 399480 * x ^ 8) /
      (720 * x ^ 6 * (x + 1) ^ 5 * p2 x) := by
  rw [w2_eq (by linarith : x ≠ -1)]
  unfold p2
  field_simp
  ring

private theorem hasDerivAt_w2 (z : ℝ) : HasDerivAt w2 (-1 / 2 + z / 6 - z ^ 3 / 180) z := by
  have hd : DifferentiableAt ℝ w2 z := by
    unfold w2
    fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold w2
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_bracketUpper {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => bracketUpper t - upperBound t)
      ((203215 + 1806072 * x + 7011015 * x ^ 2 + 15507080 * x ^ 3 + 21336405 * x ^ 4 +
    18654360 * x ^ 5 + 10086181 * x ^ 6 + 3068760 * x ^ 7 + 399480 * x ^ 8) /
      (720 * x ^ 6 * (x + 1) ^ 5 * p2 x)) x := by
  have heq : (fun t => bracketUpper t - upperBound t) =
      (fun t =>
        (((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + 0 / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          97 / (720 * t ^ 5))) - Real.log (w2 (1 / (t + 1)))) := by
    funext t
    unfold bracketUpper upperBound lowerBound
    ring
  rw [heq]
  refine (hasDerivAt_rational_combination_sub_log (e := 0) (q := 97) hx
    (hasDerivAt_w2 (1 / (x + 1))) (w2_pos hx)).congr_deriv ?_
  rw [← bracketUpper_derivative_identity hx]
  ring

private theorem bracketLower_derivative_identity {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (x + 1) ^ 2) + 1 / (6 * (x + 1) ^ 3) - 1 / (30 * (x + 1) ^ 5) + 1 / (42 * (x + 1) ^
        7)) -
      (((-1 / 2 + (1 / (x + 1)) / 6 - (1 / (x + 1)) ^ 3 / 180 + (1 / (x + 1)) ^ 5 / 5040) * (-1 / (x
          + 1) ^ 2)) / w3 (1 / (x + 1))) -
      (1 / (12 * x ^ 3) - 1 / (4 * x ^ 4) + 337 / (720 * x ^ 5)) =
    (-(41516041 + 541694671 * x + 3239782371 * x ^ 2 + 11740823213 * x ^ 3 +
    28702590497 * x ^ 4 + 49842303783 * x ^ 5 + 63001042993 * x ^ 6 +
    58363076023 * x ^ 7 + 39297523314 * x ^ 8 + 18743293086 * x ^ 9 +
    6008274720 * x ^ 10 + 1162203840 * x ^ 11 + 102664800 * x ^ 12)) /
      (5040 * x ^ 5 * (x + 1) ^ 7 * p3 x) := by
  rw [w3_eq (by linarith : x ≠ -1)]
  unfold p3
  field_simp
  ring

private theorem hasDerivAt_w3 (z : ℝ) : HasDerivAt w3 (-1 / 2 + z / 6 - z ^ 3 / 180
    + z ^ 5 / 5040) z := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 6 / 30240) (z ^ 5 / 5040) z := by
    refine (((hasDerivAt_id z).pow 6).div_const (30240 : ℝ)).congr_deriv ?_
    -- Specialize the power rule at six before normalizing the coefficient.
    change 6 * z ^ 5 * 1 / 30240 = z ^ 5 / 5040
    ring
  exact (hasDerivAt_w2 z).add hpow

private theorem hasDerivAt_bracketLower {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => bracketLower t - lowerBound t)
      ((-(41516041 + 541694671 * x + 3239782371 * x ^ 2 + 11740823213 * x ^ 3 +
    28702590497 * x ^ 4 + 49842303783 * x ^ 5 + 63001042993 * x ^ 6 +
    58363076023 * x ^ 7 + 39297523314 * x ^ 8 + 18743293086 * x ^ 9 +
    6008274720 * x ^ 10 + 1162203840 * x ^ 11 + 102664800 * x ^ 12)) /
      (5040 * x ^ 5 * (x + 1) ^ 7 * p3 x)) x := by
  have heq : (fun t => bracketLower t - lowerBound t) =
      (fun t =>
        (((-1) / (2 * (t + 1)) + (-1) / (12 * (t + 1) ^ 2) +
          1 / (120 * (t + 1) ^ 4) + (-1) / (252 * (t + 1) ^ 6)) -
        ((-1) / (24 * t ^ 2) + 1 / (12 * t ^ 3) + (-337) / (2880 * t ^ 4) +
          0 / (720 * t ^ 5))) - Real.log (w3 (1 / (t + 1)))) := by
    funext t
    unfold bracketLower lowerBound
    ring
  rw [heq]
  refine (hasDerivAt_rational_combination_sub_log (e := (-1)) (q := 0) hx
    (hasDerivAt_w3 (1 / (x + 1))) (w3_pos (1 / (x + 1)))).congr_deriv ?_
  rw [← bracketLower_derivative_identity hx]
  ring

private theorem tendsto_brackets :
    Tendsto (fun x => bracketUpper x - upperBound x) atTop (𝓝 0) ∧
      Tendsto (fun x => bracketLower x - lowerBound x) atTop (𝓝 0) := by
  have term (c d : ℝ) (n : ℕ) (hn : n ≠ 0) (hd : 0 < d) {u : ℝ → ℝ}
      (hu : Tendsto u atTop atTop) :
      Tendsto (fun x => c / (d * u x ^ n)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := c)).div_atTop ((hu.atTop_pow₀ hn).const_mul_atTop hd)
  have hx : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hy : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_mono (fun x : ℝ => le_add_of_nonneg_right zero_le_one) hx
  have hz : Tendsto (fun x : ℝ => 1 / (x + 1)) atTop (𝓝 0) := by
    simpa using term 1 1 1 (by decide) (by norm_num) hy
  have hlog (w : ℝ → ℝ) (hw : Continuous w) (hw0 : w 0 = 1) :
      Tendsto (fun x : ℝ => Real.log (w (1 / (x + 1)))) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => w (1 / (x + 1))) atTop (𝓝 (w 0)) :=
      hw.continuousAt.tendsto.comp hz
    rw [hw0] at h
    simpa using h.log (by norm_num)
  have hl2 := hlog w2 (by unfold w2; fun_prop) (by norm_num [w2])
  have hl3 := hlog w3 (by unfold w3 w2; fun_prop) (by norm_num [w3, w2])
  have u0 : Tendsto (fun x : ℝ => (-1) / (2 * (x + 1))) atTop (𝓝 0) := by
    simpa using term (-1) 2 1 (by decide) (by norm_num) hy
  have u1 := term (-1) 12 2 (by decide) (by norm_num) hy
  have u2 := term 1 120 4 (by decide) (by norm_num) hy
  have u3 := term (-1) 252 6 (by decide) (by norm_num) hy
  have a0 := term (-1) 24 2 (by decide) (by norm_num) hx
  have a1 := term 1 12 3 (by decide) (by norm_num) hx
  have a2 := term (-337) 2880 4 (by decide) (by norm_num) hx
  have a3 := term 97 720 5 (by decide) (by norm_num) hx
  constructor
  · have hU := (((u0.add u1).add u2).sub hl2).sub (((a0.add a1).add a2).add a3)
    simpa using hU.congr' (Eventually.of_forall fun t => by
      unfold bracketUpper upperBound lowerBound
      ring)
  · have hL := ((((u0.add u1).add u2).add u3).sub hl3).sub ((a0.add a1).add a2)
    simpa using hL.congr' (Eventually.of_forall fun t => by
      unfold bracketLower lowerBound
      ring)

private theorem bounds_comparison {x : ℝ} (hx : 0 < x) :
    bracketUpper x < upperBound x ∧ lowerBound x < bracketLower x := by
  constructor
  · have hU : 0 < -(bracketUpper x - upperBound x) := by
      refine lt_of_tendsto_atTop_of_hasDerivAt_neg
        (f := fun t => -(bracketUpper t - upperBound t))
        (fun y hy => by
          exact (hasDerivAt_bracketUpper (hx.trans_le hy)).neg.continuousAt.continuousWithinAt)
        (fun y hy => (hasDerivAt_bracketUpper (hx.trans hy)).neg)
        (by simpa only [neg_zero] using tendsto_brackets.1.neg) (fun y hy => ?_)
      have hy0 : 0 < y := hx.trans hy
      apply neg_neg_of_pos
      unfold p2
      positivity
    linarith
  · have hL : 0 < bracketLower x - lowerBound x := by
      refine lt_of_tendsto_atTop_of_hasDerivAt_neg
        (f := fun t => bracketLower t - lowerBound t)
        (fun y hy => (hasDerivAt_bracketLower (hx.trans_le hy)).continuousAt.continuousWithinAt)
        (fun y hy => hasDerivAt_bracketLower (hx.trans hy)) tendsto_brackets.2
        (fun y hy => ?_)
      have hy0 : 0 < y := hx.trans hy
      apply div_neg_of_neg_of_pos
      · apply neg_neg_of_pos
        positivity
      · unfold p3
        positivity
    linarith

/-- For every real `x > 0`, Mortici's strict estimate gives
`a(x) < ψ(x + 1) + log (exp (1 / (x + 1)) - 1) < a(x) + 97 / (720 x⁵)`, where
`a(x) = -1 / (24x²) + 1 / (12x³) - 337 / (2880x⁴)`. -/
theorem mortici_digamma_log_estimate {x : ℝ} (hx : 0 < x) :
    -1 / (24 * x ^ 2) + 1 / (12 * x ^ 3) - 337 / (2880 * x ^ 4) <
        Real.digamma (x + 1) + Real.log (Real.exp (1 / (x + 1)) - 1) ∧
      Real.digamma (x + 1) + Real.log (Real.exp (1 / (x + 1)) - 1) <
        -1 / (24 * x ^ 2) + 1 / (12 * x ^ 3) - 337 / (2880 * x ^ 4) +
          97 / (720 * x ^ 5) := by
  obtain ⟨h1, h2⟩ := logarithmic_bracket hx
  obtain ⟨h3, h4⟩ := bounds_comparison hx
  exact ⟨lt_trans h4 h1, lt_trans h2 h3⟩

/-- For every natural number `n ≥ 1`, writing `H_n` for the harmonic number and `γ` for the
Euler–Mascheroni constant,
`a(n) < H_n - γ + log (exp (1 / (n + 1)) - 1) < a(n) + 97 / (720 n⁵)`, where
`a(x) = -1 / (24x²) + 1 / (12x³) - 337 / (2880x⁴)`. This follows from
`mortici_digamma_log_estimate` and the identity `ψ(n + 1) = H_n - γ`. -/
theorem mortici_harmonic_log_estimate {n : ℕ} (hn : 1 ≤ n) :
    -1 / (24 * (n : ℝ) ^ 2) + 1 / (12 * (n : ℝ) ^ 3) - 337 / (2880 * (n : ℝ) ^ 4) <
        (harmonic n : ℝ) - Real.eulerMascheroniConstant +
          Real.log (Real.exp (1 / ((n : ℝ) + 1)) - 1) ∧
      (harmonic n : ℝ) - Real.eulerMascheroniConstant +
          Real.log (Real.exp (1 / ((n : ℝ) + 1)) - 1) <
        -1 / (24 * (n : ℝ) ^ 2) + 1 / (12 * (n : ℝ) ^ 3) - 337 / (2880 * (n : ℝ) ^ 4) +
          97 / (720 * (n : ℝ) ^ 5) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [Real.digamma_nat_add_one] using mortici_digamma_log_estimate hx

end TauCeti

