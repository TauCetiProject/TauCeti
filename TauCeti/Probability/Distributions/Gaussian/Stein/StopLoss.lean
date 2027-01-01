/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Stein.Solution

/-!
# The Stein equation for stop-loss tests of a squared Gaussian variable

Let `g` be a standard real Gaussian variable and `k` a real number. This file solves

`(t ^ 2 - 1) F(t) - t F'(t) = (t ^ 2 - k)⁺ - 𝔼 (g ^ 2 - k)⁺` for `t ≥ 0`

with a nondecreasing `F` of bounded derivative, where `F'(0)` is the derivative from the right. If
`X ≥ 0` satisfies `𝔼 X ^ 2 = 1` and `𝔼 (X ^ 2 - 1) F(X) ≤ 𝔼 X F'(X)` for all nondecreasing `F` of
this kind, then the equation gives `𝔼 (X ^ 2 - k)⁺ ≤ 𝔼 (g ^ 2 - k)⁺`. Since `X ^ 2` and `g ^ 2` have
the same mean, these inequalities for all `k` say that `X ^ 2` is below `g ^ 2` in the convex order.
Such an `X` is, for instance, a continuous seminorm of a centred Gaussian vector with `𝔼 X ^ 2 = 1`
(`ProbabilityTheory.IsGaussian.integral_comp_seminorm_mul_sq_le`).

## Main results

* `TauCeti.Probability.exists_nonneg_deriv_sq_sub_one_mul_sub_eq_max_sub`: the solution.

## Implementation notes

For `k ≤ 0` the right-hand side is `t ^ 2 - 1`, and `F = 1` is a solution. Let `k > 0`.
With `h(t) = (t ^ 2 - k)⁺`, let `H` be the negative of the solution
`TauCeti.Probability.steinSolution h` of the normal Stein equation, so that
`H'(w) = w H(w) + 𝔼 h(g) - h(w)`. Since `h` is even, `H(0) = 0`. The solution is `F(w) = H(w) / w`
for `w > 0`, extended continuously by `F(0) = H'(0) = 𝔼 h(g)`. For `w > 0` its derivative is
`N(w) / w ^ 2` with `N(w) = (w ^ 2 - 1) H(w) + w (𝔼 h(g) - h(w))`, and its right derivative at `0`
is `0`, because `0 ≤ N(w) / w ^ 2 ≤ w` for `0 < w ≤ √k`. At `t = 0` both sides of the equation equal
`-𝔼 h(g)`. The monotonicity of `F` and the bound on `F'` rest on the sign and size of `N`.

* Below the threshold, `w ^ 2 ≤ k`, the function `h` vanishes, and `H` and `N` are nondecreasing
  from the value `0`.
* Above it, `H(w) = w - b R(w)` with `b = 𝔼 h(g) + k - 1 ≥ 0` and `R` the Mills ratio
  `TauCeti.Probability.millsRatio`. Then `N(w) = b (w - (w ^ 2 - 1) R(w))`, which is nonnegative
  because `w R(w) < 1`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, §2.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 3.A.1, for the
  stop-loss characterisation of the convex order.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace TauCeti.Probability

variable {k : ℝ}

private theorem integrable_sq_sub (k : ℝ) :
    Integrable (fun t : ℝ ↦ t ^ 2 - k) (gaussianReal 0 1) :=
  (integrable_pow_gaussianReal 0 1 2).sub (integrable_const k)

private theorem integrable_max_sq_sub (k : ℝ) :
    Integrable (fun t : ℝ ↦ max (t ^ 2 - k) 0) (gaussianReal 0 1) :=
  (integrable_sq_sub k).pos_part

/-- The Gaussian mean of the stop-loss function `t ↦ max (t ^ 2 - k) 0`. -/
private noncomputable def slMean (k : ℝ) : ℝ := ∫ t, max (t ^ 2 - k) 0 ∂gaussianReal 0 1

private theorem slMean_nonneg (k : ℝ) : 0 ≤ slMean k :=
  integral_nonneg fun _ ↦ le_max_right _ _

private theorem integral_sq_sub (k : ℝ) : ∫ t, (t ^ 2 - k) ∂gaussianReal 0 1 = 1 - k := by
  rw [integral_sub (integrable_pow_gaussianReal 0 1 2) (integrable_const k)]
  simp [integral_sq_gaussianReal]

private theorem one_sub_le_slMean (k : ℝ) : 1 - k ≤ slMean k := by
  rw [← integral_sq_sub]
  exact integral_mono (integrable_sq_sub k) (integrable_max_sq_sub k) fun _ ↦ le_max_left _ _

/-- The negative of the Stein solution for the stop-loss function. -/
private noncomputable def slSol (k w : ℝ) : ℝ :=
  -steinSolution (fun t ↦ max (t ^ 2 - k) 0) w

private theorem hasDerivAt_slSol (k w : ℝ) :
    HasDerivAt (slSol k) (w * slSol k w + slMean k - max (w ^ 2 - k) 0) w := by
  have h := (hasDerivAt_steinSolution (integrable_max_sq_sub k) (w := w) (by fun_prop)).neg
  exact h.congr_deriv (by simp only [slSol, slMean]; ring)

private theorem slSol_zero (k : ℝ) : slSol k 0 = 0 := by
  have h := steinSolution_comp_neg (integrable_max_sq_sub k) 0
  simp only [neg_sq, neg_zero] at h
  simp only [slSol]
  linarith

/-- Beyond the threshold the solution is `w` less a multiple of the Mills ratio. -/
private theorem slSol_eq_of_le {w : ℝ} (hw : 0 ≤ w) (hk : k ≤ w ^ 2) :
    slSol k w = w - (slMean k + k - 1) * millsRatio w := by
  set b := slMean k + k - 1 with hb
  let Q (t : ℝ) : ℝ := (t - slSol k t - b * millsRatio t) * exp (-(t ^ 2 / 2))
  have hQ (t : ℝ) (ht : w ≤ t) : HasDerivAt Q 0 t := by
    have hkt : k ≤ t ^ 2 := hk.trans (pow_le_pow_left₀ hw ht 2)
    refine ((((hasDerivAt_id t).sub (hasDerivAt_slSol k t)).sub
      ((hasDerivAt_millsRatio t).const_mul b)).mul (hasDerivAt_exp_neg_sq_div_two t)).congr_deriv ?_
    rw [max_eq_left (by linarith)]
    simp only [id, Pi.sub_apply]
    rw [hb]
    ring
  have hlim : Tendsto Q atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
      refine ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_half_pos 1).mono_left
        atTop_le_cocompact).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [abs_of_nonneg ht, rpow_one]
      ring_nf
    have h2 : Tendsto (fun t : ℝ ↦ slSol k t * exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
      have := (tendsto_steinSolution_mul_exp_neg_sq_div_two (integrable_max_sq_sub k)).mono_left
        atTop_le_cocompact
      simpa [slSol] using this.neg
    have h3 : Tendsto (fun t : ℝ ↦ millsRatio t * exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun t ↦
        mul_nonneg (millsRatio_pos t).le (exp_pos _).le) ?_ h1
      filter_upwards [eventually_ge_atTop 1] with t ht
      gcongr
      nlinarith [mul_millsRatio_lt_one t, millsRatio_pos t]
    have := (h1.sub h2).sub (h3.const_mul b)
    simp only [sub_zero, mul_zero] at this
    refine this.congr fun t ↦ ?_
    simp only [Q]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hQ w le_rfl).continuousAt.continuousWithinAt
    (fun t ht ↦ hQ t (le_of_lt ht)) integrableOn_zero hlim
  simp only [integral_zero, zero_sub] at h
  have h0 : (w - slSol k w - b * millsRatio w) * exp (-(w ^ 2 / 2)) = 0 := by linarith
  have := (mul_eq_zero.1 h0).resolve_right (exp_pos _).ne'
  linarith

private theorem slSol_nonneg_of_le {w : ℝ} (hw : 0 ≤ w) (hk : w ^ 2 ≤ k) :
    0 ≤ slSol k w := by
  have hmono : MonotoneOn (fun t ↦ slSol k t * exp (-(t ^ 2 / 2))) (Icc 0 w) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
      (f' := fun t ↦ slMean k * exp (-(t ^ 2 / 2))) ?_ ?_ ?_
    · exact fun t _ ↦ ((hasDerivAt_slSol k t).continuousAt.mul (by fun_prop)).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hkt : t ^ 2 ≤ k := (pow_le_pow_left₀ ht.1.le ht.2.le 2).trans hk
      refine (((hasDerivAt_slSol k t).mul
        (hasDerivAt_exp_neg_sq_div_two t)).congr_deriv ?_).hasDerivWithinAt
      rw [max_eq_right (by linarith)]
      ring
    · exact fun t _ ↦ mul_nonneg (slMean_nonneg k) (exp_pos _).le
  have h := hmono (left_mem_Icc.2 hw) (right_mem_Icc.2 hw) hw
  simp only [slSol_zero, zero_mul] at h
  exact nonneg_of_mul_nonneg_left h (exp_pos _)

/-- The numerator of the derivative of `w ↦ slSol k w / w`. -/
private noncomputable def slNum (k w : ℝ) : ℝ :=
  (w ^ 2 - 1) * slSol k w + w * (slMean k - max (w ^ 2 - k) 0)

private theorem slNum_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ slNum k w := by
  rcases le_total (w ^ 2) k with hk | hk
  · have hmono : MonotoneOn (fun t ↦ (t ^ 2 - 1) * slSol k t + t * slMean k) (Icc 0 w) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
        (f' := fun t ↦ (t + t ^ 3) * slSol k t + t ^ 2 * slMean k) ?_ ?_ ?_
      · exact fun t _ ↦ (((by fun_prop : ContinuousAt (fun t : ℝ ↦ t ^ 2 - 1) t).mul
          (hasDerivAt_slSol k t).continuousAt).add (by fun_prop)).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hkt : t ^ 2 ≤ k := (pow_le_pow_left₀ ht.1.le ht.2.le 2).trans hk
        refine (((((hasDerivAt_pow 2 t).sub_const 1).mul (hasDerivAt_slSol k t)).add
          ((hasDerivAt_id t).mul_const (slMean k))).congr_deriv ?_).hasDerivWithinAt
        rw [max_eq_right (by linarith)]
        push_cast
        ring
      · intro t ht
        rw [interior_Icc] at ht
        have h0 := slSol_nonneg_of_le ht.1.le ((pow_le_pow_left₀ ht.1.le ht.2.le 2).trans hk)
        have h1 := slMean_nonneg k
        have h2 := ht.1.le
        positivity
    have h := hmono (left_mem_Icc.2 hw) (right_mem_Icc.2 hw) hw
    simp only [slSol_zero, zero_mul, mul_zero, add_zero] at h
    rwa [slNum, max_eq_right (by linarith), sub_zero]
  · rw [slNum, slSol_eq_of_le hw hk, max_eq_left (by linarith)]
    have hb : 0 ≤ slMean k + k - 1 := by linarith [one_sub_le_slMean k]
    have h1 := mul_millsRatio_lt_one w
    have h2 := (millsRatio_pos w).le
    have h3 : 0 ≤ w - (w ^ 2 - 1) * millsRatio w := by nlinarith
    nlinarith [mul_nonneg hb h3]

/-- The quotient `w ↦ slSol k w / w`, extended by continuity to `w = 0`. -/
private noncomputable def slQuot (k : ℝ) : ℝ → ℝ := dslope (slSol k) 0

private theorem slQuot_of_ne {w : ℝ} (hw : w ≠ 0) : slQuot k w = slSol k w / w := by
  rw [slQuot, dslope_of_ne _ hw, slope_def_field, slSol_zero, sub_zero, sub_zero]

private theorem slQuot_zero (hk : 0 ≤ k) : slQuot k 0 = slMean k := by
  rw [slQuot, dslope_same, (hasDerivAt_slSol k 0).deriv, max_eq_right (by simp [hk])]
  ring

private theorem continuousAt_slQuot_zero (k : ℝ) : ContinuousAt (slQuot k) 0 :=
  continuousAt_dslope_same.2 (hasDerivAt_slSol k 0).differentiableAt

private theorem hasDerivAt_slQuot {w : ℝ} (hw : 0 < w) :
    HasDerivAt (slQuot k) (slNum k w / w ^ 2) w := by
  have h := (hasDerivAt_slSol k w).div (hasDerivAt_id w) hw.ne'
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hw] with t ht
    rw [slQuot_of_ne ht.ne', Pi.div_apply, id]
  · simp only [slNum, id]
    ring

private theorem monotoneOn_slQuot : MonotoneOn (slQuot k) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun w ↦ slNum k w / w ^ 2)
    (fun w hw ↦ ?_) ?_ ?_
  · rcases (mem_Ici.1 hw).eq_or_lt with rfl | hw
    · exact (continuousAt_slQuot_zero k).continuousWithinAt
    · exact (hasDerivAt_slQuot hw).continuousAt.continuousWithinAt
  · intro w hw
    rw [interior_Ici] at hw
    exact (hasDerivAt_slQuot hw).hasDerivWithinAt
  · intro w hw
    rw [interior_Ici] at hw
    exact div_nonneg (slNum_nonneg (le_of_lt hw)) (sq_nonneg w)

private theorem slMean_mul_le_slSol {w : ℝ} (hw : 0 < w) (hk : 0 ≤ k) :
    slMean k * w ≤ slSol k w := by
  have h := monotoneOn_slQuot (k := k) self_mem_Ici hw.le hw.le
  rwa [slQuot_zero hk, slQuot_of_ne hw.ne', le_div_iff₀ hw] at h

private theorem slSol_le_self {w : ℝ} (hw : 0 < w) (hk : w ^ 2 ≤ k) : slSol k w ≤ w := by
  have hk0 : 0 < k := (pow_pos hw 2).trans_le hk
  have hs : 0 < √k := sqrt_pos.2 hk0
  have h := monotoneOn_slQuot (k := k) hw.le hs.le (le_sqrt_of_sq_le hk)
  rw [slQuot_of_ne hw.ne', slQuot_of_ne hs.ne', slSol_eq_of_le hs.le (sq_sqrt hk0.le).ge] at h
  have hb : 0 ≤ (slMean k + k - 1) * millsRatio √k :=
    mul_nonneg (by linarith [one_sub_le_slMean k]) (millsRatio_pos _).le
  have h1 : (√k - (slMean k + k - 1) * millsRatio √k) / √k ≤ 1 := by
    rw [div_le_one hs]
    linarith
  exact (div_le_one hw).1 (h.trans h1)

private theorem slNum_div_sq_le {w : ℝ} (hw : 0 < w) (hk : w ^ 2 ≤ k) :
    slNum k w / w ^ 2 ≤ w := by
  rw [div_le_iff₀ (by positivity), slNum, max_eq_right (by linarith)]
  nlinarith [slMean_mul_le_slSol hw ((sq_nonneg w).trans hk), slSol_le_self hw hk, sq_nonneg w]

private theorem exists_slNum_div_sq_le (hk : 0 < k) :
    ∃ C, ∀ w, 0 < w → slNum k w / w ^ 2 ≤ C := by
  have hb : 0 ≤ slMean k + k - 1 := by linarith [one_sub_le_slMean k]
  refine ⟨max √k ((slMean k + k - 1) * ((√k)⁻¹ + millsRatio 0 / k)), fun w hw ↦ ?_⟩
  rcases le_total (w ^ 2) k with h | h
  · exact ((slNum_div_sq_le hw h).trans (le_sqrt_of_sq_le h)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : √k ≤ w := (sqrt_le_left hw.le).2 h
    have h2 : millsRatio w ≤ millsRatio 0 := strictAnti_millsRatio.antitone hw.le
    have h3 := (millsRatio_pos w).le
    calc slNum k w / w ^ 2
        ≤ (slMean k + k - 1) * (w + millsRatio 0) / w ^ 2 := by
          gcongr
          rw [slNum, slSol_eq_of_le hw.le h, max_eq_left (by linarith)]
          have h4 : w - (w ^ 2 - 1) * millsRatio w ≤ w + millsRatio 0 := by nlinarith
          linarith [mul_le_mul_of_nonneg_left h4 hb]
      _ = (slMean k + k - 1) * (w⁻¹ + millsRatio 0 / w ^ 2) := by field_simp
      _ ≤ _ := by
          have := (millsRatio_pos 0).le
          gcongr

private theorem hasDerivWithinAt_slQuot_zero (hk : 0 < k) :
    HasDerivWithinAt (slQuot k) 0 (Ici 0) 0 := by
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun w hw ↦ (hasDerivAt_slQuot hw).differentiableAt.differentiableWithinAt)
    (continuousAt_slQuot_zero k).continuousWithinAt
    self_mem_nhdsWithin ?_
  refine squeeze_zero' (g := fun w ↦ w) ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    rw [(hasDerivAt_slQuot hw).deriv]
    exact div_nonneg (slNum_nonneg (le_of_lt hw)) (sq_nonneg w)
  · filter_upwards [Ioc_mem_nhdsGT (sqrt_pos.2 hk)] with w hw
    rw [(hasDerivAt_slQuot hw.1).deriv]
    exact slNum_div_sq_le hw.1 ((le_sqrt hw.1.le hk.le).1 hw.2)

/-- **A nondecreasing Stein function for stop-loss tests of a squared Gaussian variable.** For
every real `k` the equation `(t ^ 2 - 1) F t - t F' t = (t ^ 2 - k)⁺ - 𝔼 (g ^ 2 - k)⁺`, with `g` a
standard real Gaussian variable, has a solution on `[0, ∞)` that is nondecreasing and has bounded
derivative; at `t = 0` the derivative is taken from the right. In the variable `t ^ 2` this is the
Stein equation of the chi-square law with one degree of freedom. -/
theorem exists_nonneg_deriv_sq_sub_one_mul_sub_eq_max_sub (k : ℝ) :
    ∃ (F F' : ℝ → ℝ) (C : ℝ), (∀ t, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → 0 ≤ F' t) ∧ (∀ t, 0 ≤ t → F' t ≤ C) ∧
      ∀ t, 0 ≤ t → (t ^ 2 - 1) * F t - t * F' t =
        max (t ^ 2 - k) 0 - ∫ s, max (s ^ 2 - k) 0 ∂gaussianReal 0 1 := by
  rcases le_or_gt k 0 with hk | hk
  · -- The right-hand side is `t ^ 2 - 1`, and the constant function `1` is a solution.
    have hmax (t : ℝ) : max (t ^ 2 - k) 0 = t ^ 2 - k := max_eq_left (by linarith [sq_nonneg t])
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, 0, fun t _ ↦ hasDerivWithinAt_const _ _ _, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun t _ ↦ ?_⟩
    simp only [hmax, integral_sq_sub]
    ring
  obtain ⟨C, hC⟩ := exists_slNum_div_sq_le hk
  refine ⟨slQuot k, fun w ↦ slNum k w / w ^ 2, max C 0, fun t ht ↦ ?_, fun t ht ↦
    div_nonneg (slNum_nonneg ht) (sq_nonneg t), fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
    rcases ht.eq_or_lt with rfl | ht
  · simpa using hasDerivWithinAt_slQuot_zero hk
  · exact (hasDerivAt_slQuot ht).hasDerivWithinAt
  · simp
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [slQuot_zero hk.le, max_eq_right (by simp [hk.le]), slMean]
    ring
  · simp only [slQuot_of_ne ht.ne', slNum, ← slMean.eq_def]
    field_simp
    ring

end TauCeti.Probability
