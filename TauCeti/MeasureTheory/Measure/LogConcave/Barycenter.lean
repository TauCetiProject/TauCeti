/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogConcave
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The value of a log-concave density at its barycenter

Let `f` be a log-concave function on a finite-dimensional real normed space `E` of dimension `n`,
with finite and nonzero integral against an additive Haar measure `μ`. **Fradelizi's inequality**
(`TauCeti.LogConcave.apply_le_exp_finrank_mul_apply_average`) says that the value of `f` at the
barycenter `b = ⨍ y, y ∂μ.withDensity f` of the measure `f μ` controls its supremum:
`f x ≤ e ^ n * f b` for every `x`. Equivalently, for `f = e ^ (-ψ)` with `ψ` convex,
`ψ b ≤ inf ψ + n`. The constant is sharp: for `f (t) = e ^ (-(t + 1))` on `[-1, ∞)`, the
barycenter is `0` and `sup f = e * f 0`.

The proof has two steps.

* An entropy bound (`TauCeti.LogConcave.lintegral_mul_log_iSup_div_le`): with `M = sup f`,
  `∫ f log (M / f) ≤ n ∫ f`. Comparing `f` with its rescalings `x ↦ f (x₁ + t⁻¹ (x - x₁))` about
  points `x₁` gives `M ^ (t - 1) ∫ f ≤ t ^ n ∫ f ^ t` for `t ≥ 1`; differentiating at `t = 1`
  gives the bound.
* The probability measure proportional to `f μ` is carried by the open convex set
  `interior (support f)`, which therefore contains its barycenter `b`, and Jensen's inequality
  for the concave function `log f` there (`ConcaveOn.le_map_integral_of_isOpen`) bounds
  `log (M / f b)` by the mean of `log (M / f)`, which the entropy bound makes at most `n`.

This lower bound on a log-concave density at its barycenter is an input for estimates on sections
of convex bodies through their barycenter and for the compactness arguments in the construction of
moment measures.

## Main results

* `TauCeti.LogConcave.lintegral_mul_log_iSup_div_le`: `∫ f log (sup f / f) ≤ n ∫ f`.
* `TauCeti.LogConcave.apply_le_exp_finrank_mul_apply_average`: Fradelizi's inequality
  `f x ≤ e ^ n * f b`.
* `TauCeti.logConcave_and_apply_neg_one_eq_exp_one_mul_apply_average`: equality holds for
  `f (t) = e ^ (-(t + 1))` on `[-1, ∞)`.

## References

* M. Fradelizi, *Sections of convex bodies through their centroid*, Arch. Math. (Basel) 69
  (1997), 515–522.
* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Chapter 2.
-/

public section

open MeasureTheory Module Set Filter Topology
open scoped ENNReal

namespace TauCeti.LogConcave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞}

/-- Comparison with the rescalings of a log-concave function: for `t > 1`,
`(sup f) ^ (t - 1) * ∫ f ≤ t ^ n * ∫ f ^ t`. At a point `x₁`, log-concavity gives
`f x₁ ^ (t - 1) * f x ≤ f (x₁ + t⁻¹ • (x - x₁)) ^ t`, and the homothety of ratio `t⁻¹` rescales
the integral by `t ^ n`. -/
private theorem iSup_rpow_mul_lintegral_le (hf : LogConcave f) {t : ℝ} (ht : 1 < t) :
    (⨆ y, f y) ^ (t - 1) * ∫⁻ x, f x ∂μ ≤
      ENNReal.ofReal (t ^ finrank ℝ E) * ∫⁻ x, f x ^ t ∂μ := by
  have ht0 : 0 < t := by linarith
  rw [ENNReal.iSup_rpow_of_pos (by linarith), ENNReal.iSup_mul]
  refine iSup_le fun x₁ ↦ ?_
  have hpt (x : E) : f x₁ ^ (t - 1) * f x ≤ f (AffineMap.homothety x₁ t⁻¹ x) ^ t := by
    have h := hf.rpow_mul_rpow_le (x := x) (y := x₁) (inv_nonneg.2 ht0.le)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ ht.le)) (add_sub_cancel _ _)
    have hx : t⁻¹ • x + (1 - t⁻¹) • x₁ = AffineMap.homothety x₁ t⁻¹ x := by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
    rw [hx] at h
    calc f x₁ ^ (t - 1) * f x = (f x ^ t⁻¹ * f x₁ ^ (1 - t⁻¹)) ^ t := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ ht0.ne', ENNReal.rpow_one, mul_comm, sub_mul, one_mul,
            inv_mul_cancel₀ ht0.ne']
      _ ≤ _ := ENNReal.rpow_le_rpow h ht0.le
  calc f x₁ ^ (t - 1) * ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x₁ ^ (t - 1) * f x ∂μ :=
        lintegral_const_mul_le _ _
    _ ≤ ∫⁻ x, f (AffineMap.homothety x₁ t⁻¹ x) ^ t ∂μ := lintegral_mono hpt
    _ = _ := by
        rw [Measure.lintegral_comp_homothety μ (fun y ↦ f y ^ t) x₁ (inv_ne_zero ht0.ne'),
          inv_pow, inv_inv, abs_of_pos (pow_pos ht0 _)]

/-- A consequence of Bernoulli's inequality: if `0 ≤ a ≤ (1 + ε) ^ n * b` with `0 ≤ b` and
`0 ≤ ε`, then `a - b ≤ n * ε * a`. -/
private theorem sub_le_mul_of_le_one_add_pow_mul {a b ε : ℝ} (n : ℕ) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a ≤ (1 + ε) ^ n * b) : a - b ≤ n * ε * a := by
  -- Bernoulli's inequality for `-ε / (1 + ε)` gives `(1 + ε) ^ n * (1 - n ε) ≤ 1`.
  have hbern : (1 + ε) ^ n * (1 - n * ε) ≤ 1 := by
    have hle : ε / (1 + ε) ≤ ε := div_le_self hε (by linarith)
    have h1 : 1 + -(ε / (1 + ε)) = (1 + ε)⁻¹ := by field_simp; ring
    have h01 : ε / (1 + ε) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 := one_add_mul_le_pow (a := -(ε / (1 + ε))) (by linarith) n
    rw [h1, inv_pow] at h2
    have h3 : 1 - n * ε ≤ 1 + n * -(ε / (1 + ε)) := by
      nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)]
    calc (1 + ε) ^ n * (1 - n * ε) ≤ (1 + ε) ^ n * ((1 + ε) ^ n)⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (by positivity)
  suffices h' : a * (1 - n * ε) ≤ b by linarith
  rcases le_total 0 (1 - (n : ℝ) * ε) with h1 | h1
  · calc a * (1 - n * ε) ≤ (1 + ε) ^ n * b * (1 - n * ε) := mul_le_mul_of_nonneg_right h h1
      _ = (1 + ε) ^ n * (1 - n * ε) * b := by ring
      _ ≤ b := mul_le_of_le_one_left hb hbern
  · exact (mul_nonpos_of_nonneg_of_nonpos ha h1).trans hb

/-- The entropy bound at a fixed `ε > 0`: with `M = sup f`, `∫ f (1 - (f / M) ^ ε) / ε ≤ n ∫ f`.
This is `iSup_rpow_mul_lintegral_le` for `t = 1 + ε`, rearranged by Bernoulli's inequality. -/
private theorem lintegral_ofReal_mul_one_sub_rpow_div_le (hf : LogConcave f)
    (hfm : Measurable f) (htop : ∫⁻ x, f x ∂μ ≠ ∞) (hS : ⨆ y, f y ≠ ∞) (hS0 : ⨆ y, f y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x, ENNReal.ofReal ((f x).toReal * (1 - ((f x).toReal / (⨆ y, f y).toReal) ^ ε) / ε) ∂μ ≤
      finrank ℝ E * ∫⁻ x, f x ∂μ := by
  set M := (⨆ y, f y).toReal
  have hM : 0 < M := ENNReal.toReal_pos hS0 hS
  have hfne (x : E) : f x ≠ ∞ := ne_top_of_le_ne_top hS (le_iSup f x)
  set F : E → ℝ := fun x ↦ (f x).toReal
  have hF0 (x : E) : 0 ≤ F x := ENNReal.toReal_nonneg
  have hFint : Integrable F μ := integrable_toReal_of_lintegral_ne_top hfm.aemeasurable htop
  have hI1 : ENNReal.ofReal (∫ x, F x ∂μ) = ∫⁻ x, f x ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hFint (.of_forall hF0)]
    exact lintegral_congr fun x ↦ ENNReal.ofReal_toReal (hfne x)
  set g : E → ℝ := fun x ↦ F x * (F x / M) ^ ε
  have hg0 (x : E) : 0 ≤ g x := mul_nonneg (hF0 x) (by have := hF0 x; positivity)
  have hgF (x : E) : g x ≤ F x := mul_le_of_le_one_right (hF0 x) (Real.rpow_le_one
    (div_nonneg (hF0 x) hM.le) ((div_le_one hM).2 (ENNReal.toReal_mono hS (le_iSup f x))) hε.le)
  have hgnn : 0 ≤ ∫ x, g x ∂μ := integral_nonneg fun x ↦ hg0 x
  have hgint : Integrable g μ := hFint.mono' (by fun_prop)
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg0 x)]; exact hgF x)
  -- The comparison with rescalings for `t = 1 + ε`, in real form: `∫ F ≤ (1 + ε) ^ n * ∫ g`.
  have hFg (x : E) : f x ^ (1 + ε) = ENNReal.ofReal (M ^ ε * g x) := by
    rw [← ENNReal.ofReal_toReal (hfne x), ENNReal.ofReal_rpow_of_nonneg (hF0 x) (by linarith)]
    congr 1
    simp only [g, Real.div_rpow (hF0 x) hM.le, Real.rpow_one_add' (hF0 x)
      (by linarith : 1 + ε ≠ 0)]
    field_simp
  have hcomp := hf.iSup_rpow_mul_lintegral_le (μ := μ) (t := 1 + ε) (by linarith)
  rw [add_sub_cancel_left, lintegral_congr hFg, ← ofReal_integral_eq_lintegral_ofReal
    (hgint.const_mul _) (.of_forall fun x ↦ mul_nonneg (by positivity) (hg0 x)),
    integral_const_mul, ← hI1, ← ENNReal.ofReal_toReal hS, ENNReal.ofReal_rpow_of_nonneg hM.le
    hε.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomp
  have hle : ∫ x, F x ∂μ ≤ (1 + ε) ^ finrank ℝ E * ∫ x, g x ∂μ :=
    le_of_mul_le_mul_left (hcomp.trans_eq (by ring)) (by positivity : 0 < M ^ ε)
  have hI := sub_le_mul_of_le_one_add_pow_mul (finrank ℝ E) hε.le (integral_nonneg hF0) hgnn hle
  -- Rewrite the left side as `ofReal ((∫ F - ∫ g) / ε)`.
  have hdiff (x : E) : (f x).toReal * (1 - ((f x).toReal / M) ^ ε) / ε = (F x - g x) / ε := by
    simp only [g]
    ring
  simp_rw [hdiff]
  have hFgint : Integrable (fun x ↦ (F x - g x) / ε) μ := (hFint.sub hgint).div_const ε
  rw [← ofReal_integral_eq_lintegral_ofReal hFgint
    (.of_forall fun x ↦ div_nonneg (sub_nonneg.2 (hgF x)) hε.le), integral_div,
    integral_sub hFint hgint, ← hI1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hε).2 (by linarith))

/-- For `c ≥ 0` and `M > 0`, `c * (1 - (c / M) ^ ε) / ε → c * log (M / c)` as `ε → 0⁺`: the
derivative of `ε ↦ (c / M) ^ ε` at `0` is `log (c / M)`. -/
private theorem tendsto_mul_one_sub_rpow_div {c M : ℝ} (hc : 0 ≤ c) (hM : 0 < M) :
    Tendsto (fun ε ↦ c * (1 - (c / M) ^ ε) / ε) (𝓝[>] 0) (𝓝 (c * Real.log (M / c))) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hd :=
    (Real.hasStrictDerivAt_const_rpow (div_pos hc hM) 0).hasDerivAt.tendsto_slope_zero_right
  convert hd.const_mul (-c) using 1
  · ext ε
    simp only [zero_add, Real.rpow_zero, smul_eq_mul]
    ring
  · rw [Real.rpow_zero, one_mul, Real.log_div hM.ne' hc.ne', Real.log_div hc.ne' hM.ne']
    congr 1
    ring

/-- The entropy bound under the integrability hypotheses, from which the general case follows:
let `ε → 0` in `lintegral_ofReal_mul_one_sub_rpow_div_le`, by Fatou's lemma. -/
private theorem lintegral_mul_log_iSup_div_le_of_ne (hf : LogConcave f) (hfm : Measurable f)
    (h0 : ∫⁻ x, f x ∂μ ≠ 0) (htop : ∫⁻ x, f x ∂μ ≠ ∞) :
    ∫⁻ x, f x * ENNReal.ofReal (Real.log ((⨆ y, f y).toReal / (f x).toReal)) ∂μ ≤
      finrank ℝ E * ∫⁻ x, f x ∂μ := by
  have hS : ⨆ y, f y ≠ ∞ := hf.iSup_ne_top h0 htop
  have hS0 : ⨆ y, f y ≠ 0 := fun h ↦ h0 <| (lintegral_eq_zero_iff hfm).2 <|
    .of_forall fun x ↦ nonpos_iff_eq_zero.1 (h ▸ le_iSup f x)
  set M := (⨆ y, f y).toReal
  have hM : 0 < M := ENNReal.toReal_pos hS0 hS
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hεlim : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hε⟩
  set h : ℕ → E → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal ((f x).toReal * (1 - ((f x).toReal / M) ^ ε k) / ε k)
  have hlim (x : E) : Tendsto (fun k ↦ h k x) atTop
      (𝓝 (f x * ENNReal.ofReal (Real.log (M / (f x).toReal)))) := by
    have hfx : f x * ENNReal.ofReal (Real.log (M / (f x).toReal)) =
        ENNReal.ofReal ((f x).toReal * Real.log (M / (f x).toReal)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top hS (le_iSup f x))]
    rw [hfx]
    exact ENNReal.tendsto_ofReal ((tendsto_mul_one_sub_rpow_div ENNReal.toReal_nonneg hM).comp
      hεlim)
  have hhm (k : ℕ) : Measurable (h k) := by fun_prop
  calc ∫⁻ x, f x * ENNReal.ofReal (Real.log (M / (f x).toReal)) ∂μ
      = ∫⁻ x, liminf (fun k ↦ h k x) atTop ∂μ :=
        lintegral_congr fun x ↦ ((hlim x).liminf_eq).symm
    _ ≤ liminf (fun k ↦ ∫⁻ x, h k x ∂μ) atTop := lintegral_liminf_le hhm
    _ ≤ finrank ℝ E * ∫⁻ x, f x ∂μ := liminf_le_of_frequently_le' (.of_forall fun k ↦
        hf.lintegral_ofReal_mul_one_sub_rpow_div_le hfm htop hS hS0 (hε k))

/-- **The entropy bound for log-concave functions.** For a measurable log-concave function `f` on
a finite-dimensional real normed space `E`, with `M = sup f`,
`∫ f log (M / f) ≤ (finrank E) * ∫ f` against every additive Haar measure. Equivalently, for
`f = e ^ (-ψ)` with `ψ` convex, `∫ (ψ - inf ψ) e ^ (-ψ) ≤ n ∫ e ^ (-ψ)`. Equality holds for
`f (t) = e ^ (-t)` on `[0, ∞)`. -/
theorem lintegral_mul_log_iSup_div_le (hf : LogConcave f) (hfm : Measurable f) :
    ∫⁻ x, f x * ENNReal.ofReal (Real.log ((⨆ y, f y).toReal / (f x).toReal)) ∂μ ≤
      finrank ℝ E * ∫⁻ x, f x ∂μ := by
  rcases eq_or_ne (∫⁻ x, f x ∂μ) 0 with h0 | h0
  · -- Then `f = 0` almost everywhere.
    refine le_of_eq_of_le ((lintegral_eq_zero_iff' (by fun_prop)).2 ?_) zero_le
    filter_upwards [(lintegral_eq_zero_iff hfm).1 h0] with x hx
    simp [hx]
  rcases eq_or_ne (∫⁻ x, f x ∂μ) ∞ with htop | htop
  · rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn | hn
    · -- In dimension `0` the integrand vanishes: `sup f = f x`.
      have : Subsingleton E := finrank_zero_iff.1 hn
      refine le_of_eq_of_le (lintegral_eq_zero_iff' (by fun_prop) |>.2 (.of_forall fun x ↦ ?_))
        zero_le
      have hS : ⨆ y, f y = f x := by
        rw [show f = fun _ ↦ f x from funext fun y ↦ congrArg f (Subsingleton.elim y x)]
        exact ciSup_const
      rcases eq_or_ne (f x).toReal 0 with h | h
      · simp [hS, h]
      · simp [hS, div_self h]
    · rw [htop, ENNReal.mul_top (by exact_mod_cast hn.ne')]
      exact le_top
  exact hf.lintegral_mul_log_iSup_div_le_of_ne hfm h0 htop

/-- The entropy bound for the probability measure `P` proportional to `f μ`: the nonnegative
function `log (sup f / f)` is `P`-integrable, with integral at most `n`. -/
private theorem integrable_log_iSup_div_and_integral_le (hf : LogConcave f) (hfm : Measurable f)
    (hS : ⨆ y, f y ≠ ∞) :
    Integrable (fun y ↦ Real.log ((⨆ z, f z).toReal / (f y).toReal))
        ((μ.withDensity f univ)⁻¹ • μ.withDensity f) ∧
      ∫ y, Real.log ((⨆ z, f z).toReal / (f y).toReal)
        ∂((μ.withDensity f univ)⁻¹ • μ.withDensity f) ≤ finrank ℝ E := by
  have hu0 (y : E) : 0 ≤ Real.log ((⨆ z, f z).toReal / (f y).toReal) := by
    rcases (ENNReal.toReal_nonneg (a := f y)).eq_or_lt with h | h
    · simp [← h]
    · exact Real.log_nonneg ((one_le_div h).2 (ENNReal.toReal_mono hS (le_iSup f y)))
  have hlu : ∫⁻ y, ENNReal.ofReal (Real.log ((⨆ z, f z).toReal / (f y).toReal))
      ∂((μ.withDensity f univ)⁻¹ • μ.withDensity f) ≤ finrank ℝ E := by
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hfm (by fun_prop),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    calc _ ≤ (∫⁻ x, f x ∂μ)⁻¹ * (finrank ℝ E * ∫⁻ x, f x ∂μ) := by
          gcongr
          exact hf.lintegral_mul_log_iSup_div_le hfm
      _ ≤ finrank ℝ E := by
          rw [mul_comm, mul_assoc]
          exact mul_le_of_le_one_right zero_le (ENNReal.mul_inv_le_one _)
  have hm : Measurable fun y ↦ Real.log ((⨆ z, f z).toReal / (f y).toReal) := by fun_prop
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hu0)).2
    (hlu.trans_lt (ENNReal.natCast_lt_top _))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hu0) hm.aestronglyMeasurable,
    ← ENNReal.toReal_natCast]
  exact ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hlu

/-- **Fradelizi's inequality.** Let `f` be a measurable log-concave function on a
finite-dimensional real normed space `E` whose integral against an additive Haar measure `μ` is
finite and nonzero. Then at the barycenter `b = ⨍ y, y ∂μ.withDensity f` of the measure `f μ`,
`f x ≤ e ^ (finrank E) * f b` for every `x`. The constant is sharp in dimension `1`, for
`f (t) = e ^ (-(t + 1))` on `[-1, ∞)`
(`TauCeti.logConcave_and_apply_neg_one_eq_exp_one_mul_apply_average`). Both integral hypotheses
are needed: the indicator of a point has integral `0`, and `t ↦ e ^ t` on `ℝ` has infinite
integral. -/
theorem apply_le_exp_finrank_mul_apply_average (hf : LogConcave f) (hfm : Measurable f)
    (h0 : ∫⁻ x, f x ∂μ ≠ 0) (htop : ∫⁻ x, f x ∂μ ≠ ∞) (x : E) :
    f x ≤ ENNReal.ofReal (Real.exp (finrank ℝ E)) * f (⨍ y, y ∂μ.withDensity f) := by
  set ν := μ.withDensity f
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity htop
  have hν0 : ν univ ≠ 0 := by
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : NeZero ν := ⟨fun h ↦ hν0 (by simp [h])⟩
  -- The barycenter `b` is the mean of the probability measure `P` proportional to `ν`.
  set P := (ν univ)⁻¹ • ν
  set b := ⨍ y, y ∂ν
  have hint : Integrable (fun y ↦ y) P :=
    (memLp_one_iff_integrable.1 ((Measure.HasLogConcaveDensity.of_withDensity hfm hf).memLp_id 1
      ENNReal.one_ne_top)).smul_measure (ENNReal.inv_ne_top.2 hν0)
  set D := interior (Function.support f)
  have hPD : ∀ᵐ y ∂P, y ∈ D := Measure.ae_smul_measure
    ((ae_withDensity_iff hfm).2 (hf.convex_support.ae_mem_interior.mono fun _ h hy ↦ h hy)) _
  have hbP : b = ∫ y, y ∂P := average_eq' ν fun y ↦ y
  have hb : b ∈ D :=
    hbP ▸ Convex.integral_mem_of_isOpen hf.convex_support.interior isOpen_interior hPD hint
  -- `f` is bounded, and positive and finite on `D`.
  have hS : ⨆ y, f y ≠ ∞ := hf.iSup_ne_top h0 htop
  have hfne (y : E) : f y ≠ ∞ := ne_top_of_le_ne_top hS (le_iSup f y)
  set M := (⨆ y, f y).toReal
  set F : E → ℝ := fun y ↦ (f y).toReal
  have hFpos {y : E} (hy : y ∈ D) : 0 < F y := ENNReal.toReal_pos (interior_subset hy) (hfne y)
  have hM : 0 < M := (hFpos hb).trans_le (ENNReal.toReal_mono hS (le_iSup f b))
  -- `u = log (M / F)` is `P`-integrable with integral at most `n`, and `log F = log M - u` on `D`.
  set u : E → ℝ := fun y ↦ Real.log (M / F y)
  obtain ⟨huint, hu_le⟩ : Integrable u P ∧ ∫ y, u y ∂P ≤ finrank ℝ E :=
    hf.integrable_log_iSup_div_and_integral_le hfm hS
  have hlogF : (fun y ↦ Real.log (F y)) =ᵐ[P] fun y ↦ Real.log M - u y := by
    filter_upwards [hPD] with y hy
    simp only [u, Real.log_div hM.ne' (hFpos hy).ne', sub_sub_cancel]
  -- Jensen's inequality for the concave function `log F` on the open convex set `D`.
  have hconc : ConcaveOn ℝ D fun y ↦ Real.log (F y) :=
    hf.concaveOn_log_toReal hf.convex_support.interior (fun _ hy ↦ interior_subset hy)
      (fun y _ ↦ hfne y)
  have hjensen := hconc.le_map_integral_of_isOpen (hconc.continuousOn isOpen_interior)
    isOpen_interior hPD hint (((integrable_const _).sub huint).congr hlogF.symm)
  rw [integral_congr_ae hlogF, integral_sub (integrable_const _) huint, integral_const,
    probReal_univ, one_smul, ← hbP] at hjensen
  -- Hence `log (M / F b) ≤ n`, that is, `M ≤ e ^ n * F b`.
  have hMb : M ≤ Real.exp (finrank ℝ E) * F b := by
    refine (div_le_iff₀ (hFpos hb)).1 ((Real.log_le_iff_le_exp (div_pos hM (hFpos hb))).1 ?_)
    rw [Real.log_div hM.ne' (hFpos hb).ne']
    exact (sub_le_comm.1 hjensen).trans hu_le
  calc f x ≤ ⨆ y, f y := le_iSup f x
    _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal hS).symm
    _ ≤ ENNReal.ofReal (Real.exp (finrank ℝ E) * F b) := ENNReal.ofReal_le_ofReal hMb
    _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hfne b)]

end TauCeti.LogConcave

namespace TauCeti

open Set

/-- The barycenter computation for the equality case of Fradelizi's inequality:
`∫_{-1}^∞ t e ^ (-(t + 1)) dt = ∫_0^∞ (s - 1) e ^ (-s) ds = Γ(2) - Γ(1) = 0`. -/
private theorem integral_Ioi_exp_neg_add_one_mul_eq_zero :
    ∫ t in Ioi (-1 : ℝ), Real.exp (-(t + 1)) * t = 0 := by
  have htr : ∫ t in Ioi (-1 : ℝ), Real.exp (-(t + 1)) * t =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) * (s - 1) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ (-1 : ℝ)]
    congr 1
    ext s
    by_cases hs : 0 < s
    · rw [indicator_of_mem (by simpa using hs), indicator_of_mem (by simpa using hs)]
      ring_nf
    · rw [indicator_of_notMem (by simpa using hs), indicator_of_notMem (by simpa using hs)]
  have h2 : ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s = 1 := by
    have h := Real.Gamma_eq_integral (s := 2) two_pos
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at h
    norm_num at h
    exact h.symm
  have hi2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s) (Ioi 0) := by
    convert Real.GammaIntegral_convergent (s := 2) two_pos using 2 with s
    norm_num
  have hi1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (s := 1) one_pos
  rw [htr]
  simp_rw [mul_sub, mul_one]
  rw [integral_sub hi2 hi1, h2, integral_exp_neg_Ioi_zero, sub_self]

/-- **Fradelizi's inequality is sharp.** The function `f (t) = e ^ (-(t + 1))` on `[-1, ∞)`, `0`
elsewhere, is log-concave, its barycenter `⨍ t, t ∂volume.withDensity f` is `0`, and
`f (-1) = e * f 0`: equality holds at `x = -1` in
`TauCeti.LogConcave.apply_le_exp_finrank_mul_apply_average`, whose constant on `ℝ` is `e`. -/
theorem logConcave_and_apply_neg_one_eq_exp_one_mul_apply_average {f : ℝ → ℝ≥0∞}
    (hf : f = (Ici (-1)).indicator fun t ↦ ENNReal.ofReal (Real.exp (-(t + 1)))) :
    LogConcave f ∧ f (-1) = ENNReal.ofReal (Real.exp 1) * f (⨍ t, t ∂volume.withDensity f) := by
  refine ⟨?_, ?_⟩
  · have h := ((convex_Ici (-1 : ℝ)).logConcave_indicator 1).mul (logConcave_ofReal_exp_iff.2
      ((concaveOn_const (-1) convex_univ).sub (convexOn_id convex_univ)))
    convert h using 1
    ext t
    by_cases ht : t ∈ Ici (-1 : ℝ)
    · simp only [hf, Pi.mul_apply, indicator_of_mem ht, one_mul, Pi.sub_apply, id_eq]
      ring_nf
    · simp [hf, ht]
  have hfm : Measurable f := hf ▸ (by fun_prop : Measurable fun t : ℝ ↦
    ENNReal.ofReal (Real.exp (-(t + 1)))).indicator measurableSet_Ici
  have hfr (t : ℝ) :
      (f t).toReal • t = (Ici (-1)).indicator (fun t ↦ Real.exp (-(t + 1)) * t) t := by
    by_cases ht : t ∈ Ici (-1 : ℝ) <;> simp [hf, ht, (Real.exp_pos _).le]
  have hbar : ∫ t, t ∂volume.withDensity f = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul hfm (.of_forall fun t ↦ by
      by_cases ht : t ∈ Ici (-1 : ℝ) <;> simp [hf, ht])]
    simp_rw [hfr]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_Ioi_exp_neg_add_one_mul_eq_zero]
  rw [average_eq, hbar, smul_zero, hf, indicator_of_mem (by simp), indicator_of_mem (by simp),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  norm_num

end TauCeti
