/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Improper-integral asymptotics and logarithmic decay

This file extends Mathlib's improper-integral estimates with an asymptotic estimate for weighted
integrals, an Abelian limit for the averages `ε ∫_1^∞ t ^ (-ε - 1) g t`, integrability of
`(x ^ 2 + c ^ 2)⁻¹` for `c ≠ 0`, integrability at infinity of `(t (1 + log t) ^ 2)⁻¹`, and the
closed forms `∫_A^∞ dy / y² = 1 / A`, `∫_{-∞}^0 e^{a s} ds = ∫_0^∞ e^{-a s} ds = 1 / a`,
`∫_c^∞ e^{a s} ds = -e^{a c} / a` and `∫_c^∞ t ^ a dt = -c ^ (a + 1) / (a + 1)` as Lebesgue
integrals, and `∫_0^∞ e^{-a s} ds = 1 / a` and `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)` as
Bochner integrals.

It also evaluates the power-weighted sine integral on the positive half-line for exponents between
zero and one.

## Main declarations

* `TauCeti.integrable_inv_sq_add_sq`: `(x ^ 2 + c ^ 2)⁻¹` is integrable for `c ≠ 0`.
* `TauCeti.one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq` and
  `TauCeti.integrable_one_div_sqrt_mul_sqrt`: the inverse product of two quadratic square
  roots is dominated by a Cauchy integrand and is integrable for positive radii.
* `TauCeti.eventually_mul_log_abs_le_of_eventually_le_div_log`: an eventual lower bound on
  `V x / log |x|` yields the corresponding lower bound on `V x`.

* `TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_of_log_growth`: sufficient logarithmic
  growth makes an exponentially weighted polynomial integrable.
* `TauCeti.eventually_quadratic_div_log_abs_gt`: quadratic growth dominates logarithmic growth
  as `|x| → ∞`.

* `TauCeti.integrableOn_rpow_mul_sin` and `TauCeti.integral_Ioi_rpow_mul_sin`: integrability
  and the value of `∫ x in Ioi 0, x ^ (-(alpha + 1)) * sin x` for `0 < alpha < 1`.

* `TauCeti.lintegral_Ioi_inv_sq`: `∫⁻ y in Ioi A, (1 / ‖y‖₊) ^ 2 = ofReal A⁻¹` for `0 < A`, the
  integrand being the density of the hyperbolic area measure.
* `TauCeti.integral_Ioi_inv_pow_succ` and `TauCeti.integrableOn_Ioi_inv_pow_succ`:
  `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)`, and integrability, for `k ≥ 1` and `0 < c`.
* `TauCeti.integrableOn_Ioi_inv_sq`, `TauCeti.integral_Ioi_inv_sq` and
  `TauCeti.integral_Ioc_inv_sq`: the case `k = 1`, `∫_c^∞ dx / x ^ 2 = 1 / c` (for `0 ≤ c`),
  and its windowed form `∫_a^b dx / x ^ 2 = 1 / a - 1 / b` for `0 < a ≤ b`.
* `TauCeti.lintegral_Iic_ofReal_exp_mul`, `TauCeti.lintegral_Ioi_ofReal_exp_neg_mul`:
  `∫⁻ s in Iic 0, ofReal (exp (a s)) = ∫⁻ s in Ioi 0, ofReal (exp (-a s)) = ofReal a⁻¹`
  for `0 < a`.
* `TauCeti.lintegral_Ioi_ofReal_exp_mul`: `∫⁻ s in Ioi c, ofReal (exp (a s)) =
  ofReal (-exp (a c) / a)` for `a < 0`.
* `TauCeti.lintegral_Ioi_ofReal_rpow_of_lt`: `∫⁻ t in Ioi c, ofReal (t ^ a) =
  ofReal (-c ^ (a + 1) / (a + 1))` for `a < -1` and `0 < c`.
* `TauCeti.integral_Ioi_exp_neg_mul`: the Bochner integral `∫ s in Ioi 0, exp (-a s) = a⁻¹`
  for `0 < a`.

* `TauCeti.integrableAtFilter_inv_mul_one_add_log_sq`: the function
  `t ↦ (t (1 + log t) ^ 2)⁻¹` is integrable at infinity.
* `TauCeti.isLittleO_integral_rpow_sub_one_mul`: a remainder `E t = o(t)` has
  `∫ t in 1..x, t ^ (τ - 1) * E t = o(x ^ (τ + 1))`.
* `TauCeti.tendsto_smul_integral_Ioi_rpow_smul_nhdsGT_zero`: if `g t → L` as `t → ∞`, then
  `ε ∫_1^∞ t ^ (-ε - 1) g t → L` as `ε → 0⁺`. Through Mathlib's `LSeries_eq_mul_integral` this
  is the Abelian theorem for Dirichlet series.
* `TauCeti.integrableOn_Ioi_rpow_mul_log_of_lt` and `TauCeti.integral_Ioi_rpow_mul_log_of_lt`:
  integrability and the closed form `∫ t in Ioi c, t ^ a * log t =
  c ^ (a + 1) * (1 - (a + 1) * log c) / (a + 1) ^ 2` for `a < -1` and `0 < c`.
* `TauCeti.integrableOn_exp_neg_div_Ioi` and `TauCeti.integrableOn_exp_div_Iic`:
  tail integrability of `exp (-t) / t` on `(a, ∞)` for `a > 0` and `exp u / u` on `(-∞, y]`
  for `y < 0`.
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

/-- If `|x|` tends to infinity along `l`, an eventual lower bound on `V x / log |x|`
implies the corresponding lower bound on `V x`. -/
theorem eventually_mul_log_abs_le_of_eventually_le_div_log {l : Filter ℝ} {V : ℝ → ℝ} {c : ℝ}
    (habs : Tendsto (fun x : ℝ ↦ |x|) l atTop)
    (hV : ∀ᶠ x in l, c ≤ V x / Real.log |x|) :
    ∀ᶠ x in l, c * Real.log |x| ≤ V x := by
  filter_upwards [hV, habs.eventually_gt_atTop 1] with x hx hxlarge
  exact (le_div_iff₀ (Real.log_pos hxlarge)).mp hx

private theorem one_add_abs_rpow_mul_exp_neg_le {p a c x vx : ℝ}
    (ha : 0 ≤ a)
    (hx : 1 ≤ |x|) (hVx : c * log |x| ≤ vx) :
    (1 + |x|) ^ p * exp (-a * vx) ≤
      2 ^ max (a * c) 0 * (1 + |x|) ^ (p - a * c) := by
  have hxabs : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
  have hexp : exp (-a * vx) ≤ |x| ^ (-(a * c)) := by
    rw [Real.rpow_def_of_pos hxabs]
    apply exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonpos_left hVx (by linarith : -a ≤ 0)
    nlinarith [hmul]
  have hbase : 0 < 1 + |x| := by positivity
  have hratio_pos : 0 < |x| / (1 + |x|) := div_pos hxabs hbase
  have hratio_lo : (1 / 2 : ℝ) ≤ |x| / (1 + |x|) := by
    rw [le_div_iff₀ hbase]
    linarith
  have hratio_hi : |x| / (1 + |x|) ≤ 1 := by
    rw [div_le_one hbase]
    linarith
  have hratio :
      (|x| / (1 + |x|)) ^ (-(a * c)) ≤ 2 ^ max (a * c) 0 := by
    by_cases hac : 0 ≤ a * c
    · calc
        _ ≤ (1 / 2 : ℝ) ^ (-(a * c)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hratio_lo (by linarith)
        _ = 2 ^ (a * c) := by
          rw [Real.div_rpow_eq_rpow_neg_mul_rpow (by norm_num : (0 : ℝ) ≤ 1)
            (by norm_num : (0 : ℝ) < 2)]
          simp only [neg_neg, Real.one_rpow, mul_one]
        _ = _ := by rw [max_eq_left hac]
    · calc
        _ ≤ (1 : ℝ) ^ (-(a * c)) :=
          Real.rpow_le_rpow hratio_pos.le hratio_hi (by linarith)
        _ = _ := by simp [max_eq_right (le_of_not_ge hac)]
  have hfactor :
      (1 + |x|) ^ p * |x| ^ (-(a * c)) =
        (1 + |x|) ^ (p - a * c) * (|x| / (1 + |x|)) ^ (-(a * c)) := by
    symm
    rw [Real.div_rpow_eq_rpow_neg_mul_rpow hxabs.le hbase, neg_neg, ← mul_assoc,
      ← Real.rpow_add hbase]
    congr 2
    ring
  calc
    _ ≤ (1 + |x|) ^ p * |x| ^ (-(a * c)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := hfactor
    _ ≤ _ := by
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hbase.le _)

/-- A continuous potential with sufficient logarithmic growth makes the exponentially
weighted real-power factor integrable, including when the exponential coefficient is zero. -/
theorem integrable_one_add_abs_rpow_mul_exp_neg_of_log_growth {p a c : ℝ} {V : ℝ → ℝ}
    (ha : 0 ≤ a) (hq : p - a * c < -1)
    (hV : Continuous V)
    (hGrowth : ∀ᶠ x in Filter.comap abs Filter.atTop, c * log |x| ≤ V x) :
    Integrable (fun x : ℝ => (1 + |x|) ^ p * exp (-a * V x)) volume := by
  let q : ℝ := p - a * c
  have hmajor : Integrable (fun x : ℝ => (1 + |x|) ^ q) volume := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < -q := by
      simp only [Module.finrank_self, Nat.cast_one]
      dsimp [q]
      linarith
    simpa only [Real.norm_eq_abs, neg_neg] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) hdim)
  have hg : Continuous (fun x : ℝ => (1 + |x|) ^ p * exp (-a * V x)) := by
    have hbase : Continuous (fun x : ℝ => 1 + |x|) := by fun_prop
    have hexp : Continuous (fun x : ℝ => exp (-a * V x)) := by fun_prop
    exact (hbase.rpow_const (fun x => Or.inl (by positivity))).mul hexp
  have hbig : (fun x : ℝ => (1 + |x|) ^ p * exp (-a * V x)) =O[Filter.comap abs atTop]
      (fun x : ℝ => (1 + |x|) ^ q) := by
    apply Asymptotics.IsBigO.of_bound (2 ^ max (a * c) 0)
    filter_upwards [hGrowth, Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop 1)]
      with x hxGrowth hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) q)]
    exact one_add_abs_rpow_mul_exp_neg_le ha hx hxGrowth
  rw [comap_abs_atTop, ← cocompact_eq_atBot_atTop] at hbig
  exact hg.locallyIntegrable.integrable_of_isBigO_cocompact hbig
    (hmajor.integrableAtFilter _)

/-- Every fixed threshold is eventually below `x² / (2 log |x|)`
as `|x|` tends to infinity. -/
theorem eventually_quadratic_div_log_abs_gt (c : ℝ) :
    ∀ᶠ x in Filter.comap (fun x : ℝ => |x|) Filter.atTop,
      c < (x ^ 2 / 2) / log |x| := by
  rw [Filter.eventually_comap]
  apply Filter.eventually_atTop.2
  refine ⟨max (2 * max c 0 + 1) 2, ?_⟩
  intro t ht x hxt
  have htA : 2 * max c 0 + 1 ≤ t := le_trans (le_max_left _ _) ht
  have htB : 2 ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := by linarith
  have htgt : 1 < t := lt_of_lt_of_le one_lt_two htB
  have hlogpos : 0 < log t := Real.log_pos htgt
  have hlogle : log t ≤ t :=
    (Real.log_le_sub_one_of_pos htpos).trans (by linarith)
  have hmargin : 0 < t / 2 - max c 0 := by linarith
  have hquad : max c 0 * t < t ^ 2 / 2 := by
    have := mul_pos htpos hmargin
    nlinarith
  rw [← sq_abs, hxt, lt_div_iff₀ hlogpos]
  exact (mul_le_mul_of_nonneg_right (le_max_left c 0) hlogpos.le).trans_lt
    ((mul_le_mul_of_nonneg_left hlogle (le_max_right _ _)).trans_lt hquad)

/-- For `0 < alpha < 1`, the function `x ↦ x ^ (-(alpha + 1)) * sin x` is integrable on the
positive half-line. -/
theorem integrableOn_rpow_mul_sin {alpha : ℝ} (halpha : alpha ∈ Ioo 0 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-(alpha + 1)) • sin x) (Ioi 0) := by
  have hzero_major : IntegrableOn (fun x : ℝ ↦ x ^ (-alpha)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith [halpha.2])
  have hzero : IntegrableOn (fun x : ℝ ↦ x ^ (-(alpha + 1)) • sin x) (Ioo 0 1) := by
    refine hzero_major.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    calc
      x ^ (-(alpha + 1)) * |sin x| ≤ x ^ (-(alpha + 1)) * |x| := by
        exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.rpow_nonneg hx.1.le _)
      _ = x ^ (-alpha) := by
        rw [abs_of_pos hx.1]
        calc
          x ^ (-(alpha + 1)) * x = x ^ (-(alpha + 1)) * x ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = x ^ (-(alpha + 1) + 1) := (Real.rpow_add hx.1 _ _).symm
          _ = x ^ (-alpha) := by congr 1; ring
  have htop_major : IntegrableOn (fun x : ℝ ↦ x ^ (-(alpha + 1))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [halpha.1]) one_pos
  have htop_Ioi : IntegrableOn (fun x : ℝ ↦ x ^ (-(alpha + 1)) • sin x) (Ioi 1) := by
    refine htop_major.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.le) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hx.le) _) (abs_sin_le_one x)
  have htop : IntegrableOn (fun x : ℝ ↦ x ^ (-(alpha + 1)) • sin x) (Ici 1) :=
    (integrableOn_Ici_iff_integrableOn_Ioi
      (f := fun x : ℝ ↦ x ^ (-(alpha + 1)) • sin x)).2 htop_Ioi
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
  exact hzero.union htop

/-- For `0 < alpha < 1`, the power-weighted sine integral on the positive half-line is
`Γ(alpha + 1)⁻¹ * (π / (2 * cos (π * alpha / 2)))`. -/
theorem integral_Ioi_rpow_mul_sin {alpha : ℝ} (halpha : alpha ∈ Ioo 0 1) :
    ∫ x in Ioi (0 : ℝ), x ^ (-(alpha + 1)) • sin x =
      (Real.Gamma (alpha + 1))⁻¹ * (Real.pi / (2 * Real.cos (Real.pi * alpha / 2))) := by
  have hint := integrableOn_rpow_mul_sin halpha
  rw [TauCeti.integral_Ioi_rpow_neg_smul (E := ℝ) (by linarith [halpha.1]) hint]
  simp only [smul_eq_mul]
  have hlap : EqOn (fun s : ℝ ↦ s ^ alpha *
      ∫ x in Ioi (0 : ℝ), Real.exp (-(x * s)) * Real.sin x)
      (fun s ↦ s ^ alpha / (1 + s ^ 2)) (Ioi 0) := by
    intro s (hs : 0 < s)
    dsimp only
    rw [TauCeti.integral_Ioi_exp_neg_mul_mul_sin hs]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hlap]
  have hbeta := TauCeti.integral_rpow_div_one_add_sq (s := alpha + 1)
    (by linarith [halpha.1]) (by linarith [halpha.2])
  have htrig : Real.sin (Real.pi * (alpha + 1) / 2) =
      Real.cos (Real.pi * alpha / 2) := by
    rw [show Real.pi * (alpha + 1) / 2 = Real.pi * alpha / 2 + Real.pi / 2 by ring,
      Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  simpa only [show alpha + 1 - 1 = alpha by ring, htrig] using
    congrArg (fun z ↦ (Real.Gamma (alpha + 1))⁻¹ * z) hbeta

/-- The inverse quadratic `x ↦ (x ^ 2 + c ^ 2)⁻¹` is integrable when `c ≠ 0`. -/
theorem integrable_inv_sq_add_sq {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + c ^ 2)⁻¹) := by
  have hscale (x : ℝ) : (c ^ 2)⁻¹ * (1 + (x / c) ^ 2)⁻¹ = (x ^ 2 + c ^ 2)⁻¹ := by
    field_simp [hc]
    ring
  exact ((integrable_inv_one_add_sq.comp_div hc).const_mul (c ^ 2)⁻¹).congr
    (Eventually.of_forall hscale)

/-- For positive radii, the inverse product of two quadratic square roots is bounded by the
Cauchy integrand at their minimum radius. -/
theorem one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    1 / (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2)) ≤
      ((min a b) ^ 2 + t ^ 2)⁻¹ := by
  have hd : 0 < min a b := lt_min ha hb
  rw [one_div]
  apply inv_anti₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg t))
  calc
    (min a b) ^ 2 + t ^ 2 =
        Real.sqrt ((min a b) ^ 2 + t ^ 2) * Real.sqrt ((min a b) ^ 2 + t ^ 2) :=
      (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ _ := by
      gcongr <;> nlinarith [min_le_left a b, min_le_right a b]

/-- The inverse product of `sqrt (a² + t²)` and `sqrt (b² + t²)` is integrable on the whole
real line when both radii are positive. -/
theorem integrable_one_div_sqrt_mul_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ 1 /
      (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2))) := by
  have hdcont : Continuous (fun t : ℝ ↦
      Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2)) :=
    (continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).mul
      (continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
  have hcont : Continuous (fun t : ℝ ↦ 1 /
      (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2))) :=
    continuous_const.div hdcont (fun t ↦ by
      exact (mul_pos (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_pos.2 (by positivity))).ne')
  have hC : Integrable (fun t : ℝ ↦ ((min a b) ^ 2 + t ^ 2)⁻¹) := by
    simpa only [add_comm] using TauCeti.integrable_inv_sq_add_sq (lt_min ha hb).ne'
  refine hC.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq ha hb t

/-- A remainder `E` that is interval integrable on `[a, b]` with `0 < a` makes `t ^ (τ - 1) * E t`
interval integrable on `[a, b]`. -/
lemma intervalIntegrable_rpow_sub_one_mul {E : ℝ → ℝ} (τ : ℝ) {a b : ℝ}
    (hE : IntervalIntegrable E volume a b) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ t ^ (τ - 1) * E t) volume a b := by
  refine hE.continuousOn_mul fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).continuousWithinAt

/-- If `|E t| ≤ c * t` on `[T, x]` with `0 < T` and `τ ≠ -1`, then
`∫ t in T..x, t ^ (τ - 1) * E t` is bounded in absolute value by `c * ∫ t in T..x, t ^ τ`,
computed explicitly. -/
lemma abs_integral_rpow_sub_one_mul_le {E : ℝ → ℝ} {τ c T x : ℝ} (hτ : τ ≠ -1)
    (hT : 0 < T) (hx : T ≤ x)
    (hint : IntervalIntegrable (fun t ↦ t ^ (τ - 1) * E t) volume T x)
    (hbound : ∀ t ∈ Icc T x, |E t| ≤ c * t) :
    |∫ t in T..x, t ^ (τ - 1) * E t| ≤ c * ((x ^ (τ + 1) - T ^ (τ + 1)) / (τ + 1)) := by
  have h0 : (0 : ℝ) ∉ uIcc T x := by
    rw [uIcc_of_le hx]
    exact fun h ↦ hT.not_ge h.1
  calc |∫ t in T..x, t ^ (τ - 1) * E t|
      ≤ ∫ t in T..x, |t ^ (τ - 1) * E t| := intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ t in T..x, c * t ^ τ := by
        refine intervalIntegral.integral_mono_on hx hint.abs
          ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul c) fun t ht ↦ ?_
        have ht0 : 0 < t := by linarith [ht.1]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        calc t ^ (τ - 1) * |E t| ≤ t ^ (τ - 1) * (c * t) := by
              gcongr
              exact hbound t ht
          _ = c * t ^ τ := by
              rw [Real.rpow_sub_one ht0.ne']
              field_simp
    _ = c * ((x ^ (τ + 1) - T ^ (τ + 1)) / (τ + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hτ, h0⟩)]

/-- **A remainder `o(t)` integrates to `o(x ^ (τ + 1))` against `t ^ (τ - 1)`.** If `E` is
interval integrable above `1` and `E t = o(t)`, then for every exponent `τ > -1` the weighted
integral `∫ t in 1..x, t ^ (τ - 1) * E t` is `o(x ^ (τ + 1))`. -/
theorem isLittleO_integral_rpow_sub_one_mul {E : ℝ → ℝ} {τ : ℝ} (hτ : -1 < τ)
    (hE_int : ∀ x, 1 ≤ x → IntervalIntegrable E volume 1 x) (hE : E =o[atTop] id) :
    (fun x : ℝ ↦ ∫ t in (1 : ℝ)..x, t ^ (τ - 1) * E t) =o[atTop] fun x ↦ x ^ (τ + 1) := by
  have hτ1 : 0 < τ + 1 := by linarith
  have hint {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :=
    intervalIntegrable_rpow_sub_one_mul τ
      ((hE_int b (ha.trans hab)).mono_set <| by
        rw [uIcc_of_le (ha.trans hab), uIcc_of_le hab]
        exact Icc_subset_Icc ha le_rfl) (zero_lt_one.trans_le ha) hab
  rw [isLittleO_iff]
  intro ε hε
  -- Beyond a cutoff `T`, `|E t| ≤ ε' t` with `ε' = ε (τ + 1) / 2`.
  set ε' := ε * (τ + 1) / 2 with hε'
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((isLittleO_iff.mp hE (by positivity : 0 < ε')).and (eventually_ge_atTop (1 : ℝ)))
  have hT1 : 1 ≤ T := (hT T le_rfl).2
  have hbound (t : ℝ) (ht : T ≤ t) : |E t| ≤ ε' * t := by
    have h := (hT t ht).1
    have ht0 : 0 ≤ t := by linarith [(hT t ht).2]
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg ht0] at h
  -- The initial segment `∫ t in 1..T` is a constant, eventually below `ε / 2 * x ^ (τ + 1)`.
  set M := |∫ t in (1 : ℝ)..T, t ^ (τ - 1) * E t|
  filter_upwards [eventually_ge_atTop T,
    (tendsto_rpow_atTop hτ1).eventually_ge_atTop (2 * M / ε)] with x hx hxM
  have hxpow : 0 ≤ x ^ (τ + 1) := Real.rpow_nonneg (by linarith) _
  have hTpow : 0 ≤ T ^ (τ + 1) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hxpow,
    ← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hT1) (hint hT1 hx)]
  have htail := abs_integral_rpow_sub_one_mul_le hτ.ne' (zero_lt_one.trans_le hT1) hx
    (hint hT1 hx) fun t ht ↦ hbound t ht.1
  have hM : M ≤ ε / 2 * x ^ (τ + 1) := by
    rw [div_le_iff₀ hε] at hxM
    linarith
  have hε'x : ε' * ((x ^ (τ + 1) - T ^ (τ + 1)) / (τ + 1)) ≤ ε / 2 * x ^ (τ + 1) := by
    have : ε' * ((x ^ (τ + 1) - T ^ (τ + 1)) / (τ + 1)) =
        ε / 2 * (x ^ (τ + 1) - T ^ (τ + 1)) := by
      rw [hε']
      field_simp
    rw [this]
    nlinarith
  calc |(∫ t in (1 : ℝ)..T, t ^ (τ - 1) * E t) + ∫ t in T..x, t ^ (τ - 1) * E t|
      ≤ M + |∫ t in T..x, t ^ (τ - 1) * E t| := abs_add_le _ _
    _ ≤ ε * x ^ (τ + 1) := by linarith

/-- Let `ε > 0`, `c ≥ 0`, and let `g` be locally integrable on `[1, ∞)`. If `‖g t - L‖ ≤ c` for
all `t > T`, then `t ^ (-ε - 1) • (g t - L)` is integrable on `(1, ∞)`
and its integral has norm at most `∫ t in Ioc 1 T, ‖g t - L‖ + c * ∫ t in Ioi 1, t ^ (-ε - 1)`. -/
lemma integrableOn_and_norm_integral_rpow_smul_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {L : E}
    {ε c T : ℝ} (hε : 0 < ε) (hc0 : 0 ≤ c)
    (hg : LocallyIntegrableOn g (Ici 1))
    (hc : ∀ t, T < t → ‖g t - L‖ ≤ c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1) • (g t - L)) (Ioi 1) ∧
      ‖∫ t in Ioi 1, t ^ (-ε - 1) • (g t - L)‖ ≤
        (∫ t in Ioc 1 T, ‖g t - L‖) + c * ∫ t in Ioi (1 : ℝ), t ^ (-ε - 1) := by
  have hw : IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hgL : IntegrableOn (fun t ↦ g t - L) (Ioc 1 T) :=
    ((hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self).sub (integrableOn_const (by simp))
  -- An integrable majorant `b` of `t ^ (-ε - 1) • (g t - L)` on `(1, ∞)`.
  set b : ℝ → ℝ := fun t ↦ (Ioc 1 T).indicator (fun t ↦ ‖g t - L‖) t + c * t ^ (-ε - 1)
  have hb_ind : IntegrableOn ((Ioc 1 T).indicator fun t ↦ ‖g t - L‖) (Ioi 1) :=
    (IntegrableOn.integrable_indicator hgL.norm measurableSet_Ioc).integrableOn
  have hb : IntegrableOn b (Ioi 1) := hb_ind.add (hw.const_mul _)
  have hbound : ∀ t ∈ Ioi (1 : ℝ), ‖t ^ (-ε - 1) • (g t - L)‖ ≤ b t := by
    intro t (ht : 1 < t)
    have hw0 : 0 ≤ t ^ (-ε - 1) := Real.rpow_nonneg (by linarith) _
    have hw1 : t ^ (-ε - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith)
    rw [norm_smul, Real.norm_of_nonneg hw0]
    by_cases htT : t ≤ T
    · have hmem : t ∈ Ioc 1 T := ⟨ht, htT⟩
      have hbt : b t = ‖g t - L‖ + c * t ^ (-ε - 1) := by simp [b, indicator_of_mem hmem]
      rw [hbt]
      nlinarith [norm_nonneg (g t - L), mul_nonneg hc0 hw0]
    · have hmem : t ∉ Ioc 1 T := fun h ↦ htT h.2
      have hbt : b t = c * t ^ (-ε - 1) := by simp [b, indicator_of_notMem hmem]
      rw [hbt]
      have := hc t (not_le.mp htT)
      nlinarith
  have hbound_ae : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))), ‖t ^ (-ε - 1) • (g t - L)‖ ≤ b t :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbound)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-ε - 1) • (g t - L))
      (volume.restrict (Ioi 1)) := by
    refine AEStronglyMeasurable.smul ?_ ?_
    · exact (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (zero_lt_one.trans ht).ne').aestronglyMeasurable measurableSet_Ioi
    · exact (hg.aestronglyMeasurable.mono_set Ioi_subset_Ici_self).sub
        aestronglyMeasurable_const
  have hb_eq : ∫ t in Ioi 1, b t =
      (∫ t in Ioc 1 T, ‖g t - L‖) + c * ∫ t in Ioi (1 : ℝ), t ^ (-ε - 1) := by
    rw [integral_add hb_ind (hw.const_mul _), integral_const_mul,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  exact ⟨hb.mono' hmeas hbound_ae, hb_eq ▸ norm_integral_le_of_norm_le hb hbound_ae⟩

/-- **An Abelian limit for the weights `ε t ^ (-ε - 1)`.** If `g` is locally integrable on
`[1, ∞)` and `g t → L` as `t → ∞`, then the averages `ε ∫_1^∞ t ^ (-ε - 1) g t` of `g` against
the probability densities `ε t ^ (-ε - 1)` on `(1, ∞)` tend to `L` as `ε → 0⁺`. -/
theorem tendsto_smul_integral_Ioi_rpow_smul_nhdsGT_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {L : E}
    (hg : LocallyIntegrableOn g (Ici 1)) (hlim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun ε : ℝ ↦ ε • ∫ t in Ioi 1, t ^ (-ε - 1) • g t) (𝓝[>] 0) (𝓝 L) := by
  have hw_eq {ε : ℝ} (hε : 0 < ε) : ε * ∫ t in Ioi (1 : ℝ), t ^ (-ε - 1) = 1 := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow, sub_add_cancel]
    field_simp
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- Beyond `T'` the function `g` is within `δ / 2` of `L`; the part over `(1, T']` is weighted
  -- by at most `ε`, so it contributes at most `ε K`.
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hlim.eventually (Metric.closedBall_mem_nhds L (half_pos hδ)))
  set T' := max T 1
  set K := ∫ t in Ioc 1 T', ‖g t - L‖
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * K < δ / 2 :=
    (tendsto_mul_const_nhdsGT_zero K).eventually_lt_const (half_pos hδ)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hεK (hε : 0 < ε)
  obtain ⟨hint, hnorm⟩ :=
    integrableOn_and_norm_integral_rpow_smul_sub_le hε (half_pos hδ).le hg fun t ht ↦ by
      simpa [dist_eq_norm] using hT t ((le_max_left T 1).trans ht.le)
  -- Since the weights have total mass one, subtracting `L` subtracts `L` from the average.
  have hsplit : ε • ∫ t in Ioi 1, t ^ (-ε - 1) • g t =
      ε • (∫ t in Ioi 1, t ^ (-ε - 1) • (g t - L)) + L := by
    have : (fun t : ℝ ↦ t ^ (-ε - 1) • g t) =
        fun t ↦ t ^ (-ε - 1) • (g t - L) + t ^ (-ε - 1) • L := by
      ext t
      rw [← smul_add, sub_add_cancel]
    have hw : IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    rw [this, integral_add hint (hw.smul_const L), integral_smul_const,
      smul_add, smul_smul, hw_eq hε, one_smul]
  rw [dist_eq_norm, hsplit, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
  calc ε * ‖∫ t in Ioi 1, t ^ (-ε - 1) • (g t - L)‖
      ≤ ε * (K + δ / 2 * ∫ t in Ioi (1 : ℝ), t ^ (-ε - 1)) := by gcongr
    _ = ε * K + δ / 2 := by rw [mul_add, mul_left_comm, hw_eq hε, mul_one]
    _ < δ := by linarith

/-- The function `(t (1 + log t) ^ 2)⁻¹` is integrable at infinity. On `Ioi 1` it is dominated
by Mathlib's log-Cauchy density `(t (1 + (log t) ^ 2))⁻¹`. -/
theorem integrableAtFilter_inv_mul_one_add_log_sq :
    IntegrableAtFilter (fun u : ℝ ↦ (u * (1 + Real.log u) ^ 2)⁻¹) atTop := by
  refine ⟨Ioi 1, Ioi_mem_atTop 1, ?_⟩
  have hmaj : IntegrableOn (fun u : ℝ ↦ (u * (1 + Real.log u ^ 2))⁻¹) (Ioi (1 : ℝ)) :=
    ((integrableOn_Ioi_zero_inv_mul_one_add_log_sq (b := 1) one_ne_zero).congr_fun
      (fun u _ ↦ by rw [one_mul]) measurableSet_Ioi).mono_set (Ioi_subset_Ioi zero_le_one)
  refine MeasureTheory.Integrable.mono hmaj (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : (1 : ℝ) < u := hu
  have hL : (0 : ℝ) ≤ Real.log u := Real.log_nonneg hu1.le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr
  nlinarith

/-- **The improper integral of `1 / y²`**: `∫_A^∞ dy / y² = 1 / A` for `0 < A`, as a Lebesgue
integral of the nonnegative function `(1 / ‖y‖₊) ^ 2`. -/
theorem lintegral_Ioi_inv_sq {A : ℝ} (hA : 0 < A) :
    ∫⁻ y in Ioi A, (((1 / ‖y‖₊) ^ 2 : NNReal) : ENNReal) = ENNReal.ofReal A⁻¹ := by
  have hint := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hA
  have hval : ∫ y in Ioi A, y ^ (-2 : ℝ) = A⁻¹ := by
    convert integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hA using 1
    norm_num [Real.rpow_neg_one]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      Real.rpow_nonneg (hA.trans hy).le _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy : 0 < y := hA.trans hy
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [Real.rpow_neg hy.le, Real.nnNorm_of_nonneg hy.le]

private theorem eqOn_rpow_neg_inv_pow (k : ℕ) {c : ℝ} (hc : 0 < c) :
    EqOn (fun x : ℝ => x ^ (-(k + 1 : ℝ))) (fun x => (x ^ (k + 1))⁻¹) (Ioi c) :=
  fun x (hx : c < x) => by
    simp only
    rw [Real.rpow_neg (hc.trans hx).le, ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]

/-- **The improper integral of a natural inverse power**: `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)` for
`k ≥ 1` and `0 < c`, from Mathlib's `integral_Ioi_rpow_of_lt`. -/
theorem integral_Ioi_inv_pow_succ {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi c, (x ^ (k + 1))⁻¹ = (k * c ^ k)⁻¹ := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := integral_Ioi_rpow_of_lt (a := -(k + 1 : ℝ)) (by linarith) hc
  rw [show -(k + 1 : ℝ) + 1 = -(k : ℝ) by ring, Real.rpow_neg hc.le, Real.rpow_natCast,
    setIntegral_congr_fun measurableSet_Ioi (eqOn_rpow_neg_inv_pow k hc)] at h
  rw [h]
  field_simp

/-- For `k ≥ 1` and `0 < c`, the function `x ↦ 1 / x^(k+1)` is integrable on `(c, ∞)`, from
Mathlib's `integrableOn_Ioi_rpow_of_lt`. -/
theorem integrableOn_Ioi_inv_pow_succ {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => (x ^ (k + 1))⁻¹) (Ioi c) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact (integrableOn_Ioi_rpow_of_lt (by linarith) hc).congr_fun (eqOn_rpow_neg_inv_pow k hc)
    measurableSet_Ioi

/-- For `0 < c`, the function `x ↦ 1 / x ^ 2` is integrable on `(c, ∞)`: the case `k = 1` of
`TauCeti.integrableOn_Ioi_inv_pow_succ`. -/
theorem integrableOn_Ioi_inv_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi c) := by
  simpa using integrableOn_Ioi_inv_pow_succ le_rfl hc

/-- **The improper integral of `1 / x ^ 2`**: `∫_c^∞ dx / x ^ 2 = 1 / c` for `0 ≤ c`, the case
`k = 1` of `TauCeti.integral_Ioi_inv_pow_succ`. At `c = 0` both sides are `0`, the integrand
not being integrable near `0`. -/
theorem integral_Ioi_inv_sq {c : ℝ} (hc : 0 ≤ c) : ∫ x in Ioi c, (x ^ 2)⁻¹ = c⁻¹ := by
  rcases hc.eq_or_lt with rfl | hc
  · refine (integral_undef fun h ↦ not_integrableOn_Ioi_rpow (-2) ?_).trans inv_zero.symm
    refine IntegrableOn.congr_fun h (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_neg hx.le]
  · simpa using integral_Ioi_inv_pow_succ le_rfl hc

/-- `∫_a^b dx / x ^ 2 = 1 / a - 1 / b` over `(a, b]` for `0 < a ≤ b`. -/
theorem integral_Ioc_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Ioc a b, (x ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  rw [← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_Ioi_inv_sq ha) hab,
    integral_Ioi_inv_sq ha.le, integral_Ioi_inv_sq (ha.le.trans hab)]

/-- `∫_{-∞}^0 e^{a s} ds = 1 / a` for `0 < a`, as a Lebesgue integral. -/
theorem lintegral_Iic_ofReal_exp_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Iic 0, ENNReal.ofReal (Real.exp (a * s)) = ENNReal.ofReal a⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha 0)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Iic ha]
  simp

/-- `∫_c^∞ e^{a s} ds = -e^{a c} / a` for `a < 0`, as a Lebesgue integral. -/
theorem lintegral_Ioi_ofReal_exp_mul {a : ℝ} (ha : a < 0) (c : ℝ) :
    ∫⁻ s in Ioi c, ENNReal.ofReal (Real.exp (a * s)) =
      ENNReal.ofReal (-Real.exp (a * c) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha c)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi ha]

/-- `∫_0^∞ e^{-a s} ds = 1 / a` for `0 < a`, as a Lebesgue integral. -/
theorem lintegral_Ioi_ofReal_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-a * s)) = ENNReal.ofReal a⁻¹ := by
  rw [lintegral_Ioi_ofReal_exp_mul (neg_neg_of_pos ha)]
  simp

/-- `∫_0^∞ e^{-a s} ds = 1 / a` for `0 < a`, as a Bochner integral. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi 0, Real.exp (-a * s) = a⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp

/-- `∫_c^∞ t ^ a dt = -c ^ (a + 1) / (a + 1)` for `a < -1` and `0 < c`, as a Lebesgue
integral. -/
theorem lintegral_Ioi_ofReal_rpow_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ a) = ENNReal.ofReal (-c ^ (a + 1) / (a + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hc)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      (Real.rpow_pos_of_pos (hc.trans ht) _).le)), integral_Ioi_rpow_of_lt ha hc]

/-- For `a < -1` and `0 < c`, the function `t ↦ t ^ a * log t` is integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_rpow_mul_log_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * Real.log t) (Ioi c) := by
  set M := max c 1
  have hM1 : 1 ≤ M := le_max_right c 1
  have h_cpt : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.log t) (Ioc c M) := by
    refine (ContinuousOn.integrableOn_Icc (a := c) (b := M) ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_id.rpow_const fun t (ht : t ∈ Icc c M) ↦ Or.inl (hc.trans_le ht.1).ne').mul
      (continuousOn_log.mono fun t (ht : t ∈ Icc c M) ↦ (hc.trans_le ht.1).ne')
  have h_tail : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.log t) (Ioi M) := by
    simpa only [sub_sub_cancel] using
      (integrableOn_rpow_mul_log (η := -1 - a) (by linarith)).mono_set (Ioi_subset_Ioi hM1)
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left c 1)]
  exact h_cpt.union h_tail

/-- **The improper integral `∫_c^∞ t ^ a * log t dt`** for `a < -1` and `0 < c`. -/
theorem integral_Ioi_rpow_mul_log_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫ t in Ioi c, t ^ a * Real.log t =
      c ^ (a + 1) * (1 - (a + 1) * Real.log c) / (a + 1) ^ 2 := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd : ∀ t ∈ Ici c,
      HasDerivAt (fun x : ℝ ↦ ((a + 1) * (x ^ (a + 1) * Real.log x) - x ^ (a + 1)) / (a + 1) ^ 2)
        (t ^ a * Real.log t) t := fun t (ht : c ≤ t) ↦ by
    have ht0 : t ≠ 0 := (hc.trans_le ht).ne'
    refine ((((Real.hasDerivAt_rpow_mul_log (a + 1) ht0).const_mul (a + 1)).sub
      (Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl ht0))).div_const
      ((a + 1) ^ 2)).congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp
    ring
  have hlim_log : Tendsto (fun t : ℝ ↦ t ^ (a + 1) * Real.log t) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop (by linarith : 0 < -(a + 1))).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, neg_neg, mul_comm]
  have hlim_rpow : Tendsto (fun t : ℝ ↦ t ^ (a + 1)) atTop (𝓝 0) :=
    by simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(a + 1))
  have ht : Tendsto
      (fun t : ℝ ↦ ((a + 1) * (t ^ (a + 1) * Real.log t) - t ^ (a + 1)) / (a + 1) ^ 2)
      atTop (𝓝 0) := by
    simpa using ((hlim_log.const_mul (a + 1)).sub hlim_rpow).div_const ((a + 1) ^ 2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_Ioi_rpow_mul_log_of_lt ha hc) ht]
  ring

/-- `t ↦ exp (-t) / t` is integrable on `(a, ∞)` for every `a > 0`. -/
theorem integrableOn_exp_neg_div_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t) (Ioi a) := by
  refine Integrable.mono' (g := fun t : ℝ ↦ Real.exp (-t) / a)
    ((integrableOn_exp_neg_Ioi a).div_const a)
    ((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : a < t)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (ha.trans ht)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le ha ht.le

/-- `u ↦ exp u / u` is integrable on `(-∞, y]` whenever `y < 0`. -/
theorem integrableOn_exp_div_Iic {y : ℝ} (hy : y < 0) :
    IntegrableOn (fun u : ℝ ↦ Real.exp u / u) (Iic y) := by
  have hcomp := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
    (Homeomorph.neg ℝ).measurableEmbedding).mpr (integrableOn_exp_neg_div_Ioi (neg_pos.mpr hy))
  have hIio : IntegrableOn (fun u : ℝ ↦ Real.exp u / u) (Iio y) := by
    simpa [Function.comp_def, div_neg] using hcomp.neg
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  exact hIio

end TauCeti
