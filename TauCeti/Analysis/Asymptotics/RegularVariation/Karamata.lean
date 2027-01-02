/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Karamata's theorem

Let `U` be measurable, regularly varying at `∞` with index `ρ ≥ -1`, and integrable on every
interval `(c, x]`. *Karamata's theorem* says that the integral `V x = ∫ t in c..x, U t` is
comparable with `x * U x`: `x * U x / V x → ρ + 1`, and `V` is regularly varying with index
`ρ + 1` as soon as it is eventually positive, which is automatic for `ρ > -1` and for `U ≥ 0`.
The lower limit `c` is arbitrary, since only the behaviour at `∞` matters; the usual `∫_0^x U`
is the case `c = 0`.
This is how the tail `x ↦ P(X > x)` of a law with infinite mean is compared with its integral,
the truncated mean, in renewal theory and for domains of attraction of stable laws.

If the index is `ρ < -1`, then `U` is integrable at `∞`, and for `ρ ≤ -1` the same comparison holds
for the integrals over `(x, ∞)`: `x * U x / ∫ t in Ioi x, U t → -(ρ + 1)`. This gives the tail of a
law with a regularly varying density.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_integral_div_mul`: for `0 < a, b`,
  `(∫ t in x * a..x * b, U t) / (x * U x) → ∫ s in a..b, s ^ ρ`, for every index `ρ`.
* `TauCeti.IsRegularlyVarying.tendsto_mul_div_integral`: **Karamata's theorem**, for `ρ ≥ -1`,
  `x * U x / ∫ t in c..x, U t → ρ + 1` (Bingham–Goldie–Teugels, Theorem 1.5.11(i) with
  `σ = 0`; Resnick, Theorem 2.1(a)).
* `TauCeti.IsRegularlyVarying.integral_of_eventually_pos`,
  `TauCeti.IsRegularlyVarying.integral_of_neg_one_lt`, `TauCeti.IsRegularlyVarying.integral`:
  the integral `x ↦ ∫ t in c..x, U t` is regularly varying with index `ρ + 1` when it is
  eventually positive, when `ρ > -1`, and when `ρ ≥ -1` and `U ≥ 0` on `(c, ∞)`.
* `TauCeti.IsRegularlyVarying.eventually_integrableOn_Ioi`: for `ρ < -1`, `U` is integrable on
  `(x, ∞)` for large `x`.
* `TauCeti.IsRegularlyVarying.tendsto_mul_div_integral_Ioi`: **Karamata's theorem** for the
  integrals over `(x, ∞)`, for `ρ ≤ -1`, `x * U x / ∫ t in Ioi x, U t → -(ρ + 1)`
  (Bingham–Goldie–Teugels, Theorem 1.5.11(ii) with `σ = 0`).
* `TauCeti.IsRegularlyVarying.integral_Ioi`: `x ↦ ∫ t in Ioi x, U t` is regularly varying with
  index `ρ + 1` when `U` is integrable at `∞`, in particular when `U` is measurable and `ρ < -1`.

## Implementation notes

The scaled integrals `∫ t in x * a..x * b, U t` are `x` times `∫ s in a..b, U (x * s)`, and
the uniform convergence theorem lets dominated convergence pass to the limit in
`∫ s in a..b, U (x * s) / U x`. For `ρ > -1`, Potter's bound controls the piece
`∫ t in x₀..x * a, U t` by a multiple of `a ^ ((ρ + 1) / 2) * x * U x`, and the remaining piece
`∫ t in x * a..x, U t` is asymptotic to `(1 - a ^ (ρ + 1)) / (ρ + 1) * x * U x`; let `a → 0`.
For `ρ = -1` the pieces over `[x * a, x]` and over `[x, x / a]` are both asymptotic to
`log (1 / a) * x * U x`, and since `V` is eventually nondecreasing one of them bounds `|V x|`
from below; so `|V x| / (x * U x) → ∞`. No sign condition on `U` is needed for the limit of
`x * U x / V x`.

For `ρ < -1` the integral over `(x, ∞)` is `x * U x` times `∫ s in Ioi 1, U (x * s) / U x`, and
Potter's bound dominates the integrand by a multiple of `s ^ ((ρ - 1) / 2)`, which is integrable.
For `ρ = -1` that integral, if finite, is at least the piece over `[x, x * b]`, which is asymptotic
to `log b * x * U x`; let `b → ∞`. The regular variation of `x ↦ ∫ t in Ioi x, U t` needs neither
argument: the limit `U (t * l) / U t → l ^ ρ` can be integrated over `t ∈ (x, ∞)`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §1.5.
* S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer, 2007,
  Theorem 2.1 (pp. 25–28).
-/

public section

open Filter Set MeasureTheory Topology intervalIntegral

namespace TauCeti

variable {ρ c : ℝ} {U : ℝ → ℝ}

/-- For a measurable function `U` regularly varying with index `ρ`, the integral of `U` over
`[x * a, x * b]` is asymptotic to `x * U x * ∫ s in a..b, s ^ ρ`, for `a, b > 0`. -/
theorem IsRegularlyVarying.tendsto_integral_div_mul (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x ↦ (∫ t in x * a..x * b, U t) / (x * U x)) atTop
      (𝓝 (∫ s in a..b, s ^ ρ)) := by
  have hab : 0 < min a b := lt_min ha hb
  have hunif : TendstoUniformlyOn (fun t s ↦ U (t * s) / U t) (fun s ↦ s ^ ρ) atTop
      (uIcc a b) := h.tendstoUniformlyOn hU hab
  have hpos : ∀ s ∈ uIcc a b, 0 < s := fun s hs ↦ hab.trans_le hs.1
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ ρ) (uIcc a b) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hpos s hs).ne'
  have hlim : Tendsto (fun x ↦ ∫ s in a..b, U (x * s) / U x) atTop
      (𝓝 (∫ s in a..b, s ^ ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ |s ^ ρ| + 1)
      (.of_forall fun x ↦ ((hU.comp (measurable_const_mul x)).div_const _).aestronglyMeasurable)
      ?_ (hcont.abs.add continuousOn_const).intervalIntegrable
      (.of_forall fun s hs ↦ h.tendsto_div s (hpos s (uIoc_subset_uIcc hs)))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos] with x hx
    refine .of_forall fun s hs ↦ ?_
    have := hx s (uIoc_subset_uIcc hs)
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (U (x * s) / U x) (s ^ ρ),
      abs_sub_comm (s ^ ρ) (U (x * s) / U x)]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left _ hx.ne', smul_eq_mul]
  ring

/-- Potter's bound, integrated: for `ρ > -1`, on a late half-line `[x₀, ∞)` where `U > 0`, the
integral of `U` over `[x₀, y]` is at most `4 / (ρ + 1) * x * U x * (y / x) ^ ((ρ + 1) / 2)`
for `x₀ ≤ y ≤ x`. -/
private theorem exists_integral_le (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hint : ∀ x, IntegrableOn U (Ioc c x)) (hρ : -1 < ρ) :
    ∃ x₀ > 0, c ≤ x₀ ∧ (∀ x ≥ x₀, 0 < U x) ∧ ∀ x y, x₀ ≤ y → y ≤ x →
      ∫ t in x₀..y, U t ≤ 4 / (ρ + 1) * (x * U x) * (y / x) ^ ((ρ + 1) / 2) := by
  set σ := (ρ + 1) / 2 with hσ_def
  have hσ : 0 < σ := by rw [hσ_def]; linarith
  obtain ⟨x₁, hx₁, hpos, hpot⟩ := h.potter_bound hU hσ one_lt_two
  -- Raise the threshold above `c`, so that `U` is integrable on `[x₀, y]`.
  set x₀ := max x₁ c
  have hx₀ : 0 < x₀ := lt_max_of_lt_left hx₁
  have hx₁₀ : x₁ ≤ x₀ := le_max_left _ _
  refine ⟨x₀, hx₀, le_max_right _ _, fun x hx ↦ hpos x (hx₁₀.trans hx),
    fun x y hy hyx ↦ ?_⟩
  have hx : 0 < x := hx₀.trans_le (hy.trans hyx)
  have hUx := hpos x (hx₁₀.trans (hy.trans hyx))
  -- Pointwise, `U t ≤ 2 * U x * (t / x) ^ (σ - 1)` for `x₀ ≤ t ≤ x`.
  have hpt : ∀ t ∈ Icc x₀ y, U t ≤ 2 * U x / x ^ (σ - 1) * t ^ (σ - 1) := by
    intro t ht
    have ht0 : 0 < t := hx₀.trans_le ht.1
    have h1 := hpot x t (hx₁₀.trans (hy.trans hyx)) (hx₁₀.trans ht.1)
    have hle : t / x ≤ 1 := (div_le_one hx).2 (ht.2.trans hyx)
    rw [max_eq_right (Real.rpow_le_rpow_of_exponent_ge (div_pos ht0 hx) hle (by linarith)),
      show ρ - σ = σ - 1 by rw [hσ_def]; ring, div_le_iff₀ hUx,
      Real.div_rpow ht0.le hx.le] at h1
    calc U t ≤ 2 * (t ^ (σ - 1) / x ^ (σ - 1)) * U x := h1
      _ = _ := by ring
  have hint' : IntervalIntegrable U volume x₀ y :=
    .of_forall_integrableOn_Ioc hint (le_max_right _ _) ((le_max_right _ _).trans hy)
  calc ∫ t in x₀..y, U t ≤ ∫ t in x₀..y, 2 * U x / x ^ (σ - 1) * t ^ (σ - 1) :=
        integral_mono_on hy hint'
          ((intervalIntegrable_rpow' (by linarith)).const_mul _) hpt
    _ = 2 * U x / x ^ (σ - 1) * ((y ^ σ - x₀ ^ σ) / σ) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          sub_add_cancel]
    _ ≤ 2 * U x / x ^ (σ - 1) * (y ^ σ / σ) := by
        gcongr
        exact sub_le_self _ (Real.rpow_nonneg hx₀.le _)
    _ = 4 / (ρ + 1) * (x * U x) * (y / x) ^ σ := by
        rw [Real.div_rpow (hx₀.le.trans hy) hx.le, Real.rpow_sub_one hx.ne', hσ_def]
        field_simp
        ring

/-- For `ρ > -1` and `0 < a < 1`, the ratio `(∫ t in c..x, U t) / (x * U x)` is eventually
within `4 / (ρ + 1) * a ^ ((ρ + 1) / 2) + η` of `∫ s in a..1, s ^ ρ = (1 - a ^ (ρ + 1)) / (ρ + 1)`:
the piece over `[c, x₀]` is negligible, the piece over `[x₀, x * a]` is controlled by Potter's
bound, and the piece over `[x * a, x]` converges. -/
private theorem eventually_abs_integral_div_mul_sub_le (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) (hint : ∀ x, IntegrableOn U (Ioc c x)) (hρ : -1 < ρ) {a : ℝ}
    (ha : a ∈ Ioo 0 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in atTop, |(∫ t in c..x, U t) / (x * U x) - (1 - a ^ (ρ + 1)) / (ρ + 1)| ≤
      4 / (ρ + 1) * a ^ ((ρ + 1) / 2) + η := by
  obtain ⟨x₀, hx₀, hcx₀, hpos, htail⟩ := exists_integral_le h hU hint hρ
  have hW : Tendsto (fun x ↦ x * U x) atTop atTop := by
    have hW' : IsRegularlyVarying (ρ + 1) (fun x ↦ x * U x) := by
      have := (isRegularlyVarying_rpow 1).mul h
      rw [add_comm] at this
      exact this.congr (.of_forall fun x ↦ by simp)
    exact hW'.tendsto_atTop (measurable_id.mul hU) (by linarith)
  have hlim := h.tendsto_integral_div_mul hU ha.1 one_pos
  rw [integral_rpow (Or.inl hρ), Real.one_rpow] at hlim
  have hii : ∀ {a b : ℝ}, c ≤ a → c ≤ b → IntervalIntegrable U volume a b :=
    .of_forall_integrableOn_Ioc hint
  filter_upwards [Metric.tendsto_nhds.mp hlim (η / 2) (by positivity),
    hW.eventually (eventually_gt_atTop 0),
    hW.eventually (eventually_ge_atTop (2 * |∫ t in c..x₀, U t| / η)),
    eventually_ge_atTop (x₀ / a)] with x hx1 hW0 hx3 hx4
  have hxa : x₀ ≤ x * a := (div_le_iff₀ ha.1).1 hx4
  have hx : 0 < x := pos_of_mul_pos_left (hx₀.trans_le hxa) ha.1.le
  rw [mul_one, Real.dist_eq] at hx1
  have hxa' : x * a ≤ x := mul_le_of_le_one_right hx.le ha.2.le
  -- Split `[c, x]` at `x₀` and at `x * a`.
  rw [← integral_add_adjacent_intervals (hii le_rfl (hcx₀.trans hxa)) (hii (hcx₀.trans hxa)
      (hcx₀.trans (hxa.trans hxa'))), ← integral_add_adjacent_intervals (hii le_rfl hcx₀)
      (hii hcx₀ (hcx₀.trans hxa)), add_div, add_div]
  have hA : |(∫ t in c..x₀, U t) / (x * U x)| ≤ η / 2 := by
    rw [abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
    rw [div_le_iff₀ hη] at hx3
    linarith
  have hB0 : 0 ≤ (∫ t in x₀..x * a, U t) / (x * U x) :=
    div_nonneg (integral_nonneg hxa fun t ht ↦ (hpos t ht.1).le) hW0.le
  have hB : (∫ t in x₀..x * a, U t) / (x * U x) ≤ 4 / (ρ + 1) * a ^ ((ρ + 1) / 2) := by
    rw [div_le_iff₀ hW0]
    have := htail x (x * a) hxa hxa'
    rw [mul_div_cancel_left₀ _ hx.ne'] at this
    linarith
  rw [abs_le] at hA ⊢
  rw [abs_lt] at hx1
  constructor <;> linarith

/-- Karamata's theorem for `ρ > -1`, in the form `(∫ t in c..x, U t) / (x * U x) → 1 / (ρ + 1)`.
-/
private theorem tendsto_integral_div_mul_self (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hint : ∀ x, IntegrableOn U (Ioc c x)) (hρ : -1 < ρ) :
    Tendsto (fun x ↦ (∫ t in c..x, U t) / (x * U x)) atTop (𝓝 (ρ + 1)⁻¹) := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have hσ : 0 < (ρ + 1) / 2 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose `a ∈ (0, 1)` with both error terms below `ε / 3`.
  have h1 : Tendsto (fun a : ℝ ↦ 4 / (ρ + 1) * a ^ ((ρ + 1) / 2)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hσ.ne'] using
      ((Real.continuous_rpow_const hσ.le).tendsto 0).const_mul (4 / (ρ + 1))
  have h2 : Tendsto (fun a : ℝ ↦ a ^ (ρ + 1) / (ρ + 1)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hρ1.ne'] using
      ((Real.continuous_rpow_const hρ1.le).tendsto 0).div_const (ρ + 1)
  obtain ⟨a, ⟨hεa, hεa'⟩, ha⟩ :=
    ((((h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and
      (h2.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  filter_upwards [eventually_abs_integral_div_mul_sub_le h hU hint hρ ha
    (by positivity : 0 < ε / 4)] with x hx
  have hinv : (ρ + 1)⁻¹ = (1 - a ^ (ρ + 1)) / (ρ + 1) + a ^ (ρ + 1) / (ρ + 1) := by
    field_simp
    ring
  have hpos : 0 ≤ a ^ (ρ + 1) / (ρ + 1) := div_nonneg (Real.rpow_nonneg ha.1.le _) hρ1.le
  rw [Real.dist_eq, hinv]
  rw [abs_le] at hx
  rw [abs_lt]
  constructor <;> linarith

/-- For `ρ = -1`, `|∫ t in c..x, U t|` eventually exceeds every multiple of `x * U x`. The pieces
of the integral over `[x * a, x]` and over `[x, x / a]` are asymptotic to `log (1 / a) * x * U x`,
and as the integral is eventually nondecreasing, one of them bounds its absolute value. -/
private theorem eventually_mul_le_abs_integral (h : IsRegularlyVarying (-1) U)
    (hU : Measurable U) (hint : ∀ x, IntegrableOn U (Ioc c x)) (M : ℝ) :
    ∀ᶠ x in atTop, M * (x * U x) ≤ |∫ t in c..x, U t| := by
  obtain ⟨x₀, hx₀, hcx₀, hpos⟩ : ∃ x₀ > 0, c ≤ x₀ ∧ ∀ x ≥ x₀, 0 < U x := by
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 h.eventually_pos
    exact ⟨max x₀ (max 1 c), by positivity, (le_max_right _ _).trans (le_max_right _ _),
      fun x hx ↦ hx₀ x ((le_max_left _ _).trans hx)⟩
  have hii : ∀ {a b : ℝ}, c ≤ a → c ≤ b → IntervalIntegrable U volume a b :=
    .of_forall_integrableOn_Ioc hint
  set a := Real.exp (-(|M| + 1))
  set b := Real.exp (|M| + 1)
  have ha0 : 0 < a := Real.exp_pos _
  have hb1 : 1 < b := Real.one_lt_exp_iff.2 (by positivity)
  have hlog : ∀ {c d : ℝ}, 0 < c → 0 < d → ∫ s in c..d, s ^ (-1 : ℝ) = Real.log (d / c) := by
    intro c d hc hd
    simp only [Real.rpow_neg_one]
    exact integral_inv_of_pos hc hd
  have hl1 := h.tendsto_integral_div_mul hU ha0 one_pos
  have hl2 := h.tendsto_integral_div_mul hU one_pos (zero_lt_one.trans hb1)
  rw [hlog ha0 one_pos, one_div, ← Real.exp_neg, neg_neg, Real.log_exp] at hl1
  rw [hlog one_pos (zero_lt_one.trans hb1), div_one, Real.log_exp] at hl2
  have hM : M < |M| + 1 := (le_abs_self M).trans_lt (lt_add_one _)
  by_cases hcase : ∃ y₀ ≥ x₀, 0 ≤ ∫ t in c..y₀, U t
  · -- Eventually `V (x * a) ≥ 0`, and `V x ≥ ∫ t in x * a..x, U t`.
    obtain ⟨y₀, hy₀, hVy₀⟩ := hcase
    filter_upwards [hl1.eventually (lt_mem_nhds hM), eventually_ge_atTop (y₀ / a),
      eventually_ge_atTop x₀] with x hx1 hxy hx
    have hW : 0 < x * U x := mul_pos (hx₀.trans_le hx) (hpos x hx)
    have hxa : y₀ ≤ x * a := (div_le_iff₀ ha0).1 hxy
    rw [mul_one, lt_div_iff₀ hW] at hx1
    -- `V` is nondecreasing on `[x₀, ∞)`.
    have hV : (∫ t in c..y₀, U t) ≤ ∫ t in c..x * a, U t := by
      rw [← sub_nonneg, integral_interval_sub_left (hii le_rfl (hcx₀.trans (hy₀.trans hxa)))
        (hii le_rfl (hcx₀.trans hy₀))]
      exact integral_nonneg hxa fun t ht ↦ (hpos t (hy₀.trans ht.1)).le
    rw [← integral_add_adjacent_intervals (hii le_rfl (hcx₀.trans (hy₀.trans hxa)))
      (hii (hcx₀.trans (hy₀.trans hxa)) (hcx₀.trans hx))]
    exact (by linarith : M * (x * U x) ≤ _).trans (le_abs_self _)
  · -- `V < 0` on `[x₀, ∞)`, and `-V x ≥ ∫ t in x..x * b, U t`.
    simp only [not_exists, not_and, not_le] at hcase
    filter_upwards [hl2.eventually (lt_mem_nhds hM), eventually_ge_atTop x₀] with x hx2 hx
    have hx0 : 0 < x := hx₀.trans_le hx
    have hW : 0 < x * U x := mul_pos hx0 (hpos x hx)
    have hxb : x ≤ x * b := le_mul_of_one_le_right hx0.le hb1.le
    rw [mul_one, lt_div_iff₀ hW] at hx2
    have hV := hcase (x * b) (hx.trans hxb)
    rw [← integral_add_adjacent_intervals (hii le_rfl (hcx₀.trans hx))
      (hii (hcx₀.trans hx) (hcx₀.trans (hx.trans hxb)))] at hV
    exact (by linarith : M * (x * U x) ≤ -∫ t in c..x, U t).trans (neg_le_abs _)

/-- Karamata's theorem for `ρ = -1`: `x * U x / ∫ t in c..x, U t → 0`. -/
private theorem tendsto_mul_div_integral_of_eq_neg_one (h : IsRegularlyVarying (-1) U)
    (hU : Measurable U) (hint : ∀ x, IntegrableOn U (Ioc c x)) :
    Tendsto (fun x ↦ x * U x / ∫ t in c..x, U t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_mul_le_abs_integral h hU hint (2 / ε), h.eventually_pos,
    eventually_gt_atTop 0] with x hk hUx hx
  have hW : 0 < x * U x := mul_pos hx hUx
  have hV : 0 < |∫ t in c..x, U t| := lt_of_lt_of_le (mul_pos (by positivity) hW) hk
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hW, div_lt_iff₀ hV]
  calc x * U x = ε / 2 * (2 / ε * (x * U x)) := by field_simp
    _ ≤ ε / 2 * |∫ t in c..x, U t| := by gcongr
    _ < ε * |∫ t in c..x, U t| := by gcongr; linarith

/-- **Karamata's theorem.** If `U` is measurable, regularly varying with index `ρ ≥ -1` and
integrable on every `(c, x]`, then `x * U x / ∫ t in c..x, U t → ρ + 1`. -/
theorem IsRegularlyVarying.tendsto_mul_div_integral (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) (hint : ∀ x, IntegrableOn U (Ioc c x)) (hρ : -1 ≤ ρ) :
    Tendsto (fun x ↦ x * U x / ∫ t in c..x, U t) atTop (𝓝 (ρ + 1)) := by
  rcases hρ.lt_or_eq with hρ | rfl
  · have := (tendsto_integral_div_mul_self h hU hint hρ).inv₀
      (inv_ne_zero (by linarith : ρ + 1 ≠ 0))
    simpa only [inv_div, inv_inv] using this
  · simpa using tendsto_mul_div_integral_of_eq_neg_one h hU hint

/-- If `U` is measurable, regularly varying with index `ρ ≥ -1` and integrable on every
`(c, x]`, and its integral `x ↦ ∫ t in c..x, U t` is eventually positive, then this integral is
regularly varying with index `ρ + 1`. -/
theorem IsRegularlyVarying.integral_of_eventually_pos (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) (hint : ∀ x, IntegrableOn U (Ioc c x)) (hρ : -1 ≤ ρ)
    (hV : ∀ᶠ x in atTop, 0 < ∫ t in c..x, U t) :
    IsRegularlyVarying (ρ + 1) (fun x ↦ ∫ t in c..x, U t) where
  eventually_pos := hV
  tendsto_div l hl := by
    have hlim := ((h.tendsto_integral_div_mul hU one_pos hl).mul
      (h.tendsto_mul_div_integral hU hint hρ)).const_add 1
    have hval : 1 + (∫ s in (1 : ℝ)..l, s ^ ρ) * (ρ + 1) = l ^ (ρ + 1) := by
      rcases hρ.lt_or_eq with hρ | rfl
      · rw [integral_rpow (Or.inl hρ), Real.one_rpow,
          div_mul_cancel₀ _ (by linarith : ρ + 1 ≠ 0)]
        ring
      · norm_num
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hV, eventually_gt_atTop 0, h.eventually_pos, eventually_ge_atTop c,
      eventually_ge_atTop (c / l)] with x hVx hx hUx hcx hcxl
    rw [div_le_iff₀ hl] at hcxl
    rw [mul_one, div_mul_div_cancel₀ (mul_pos hx hUx).ne',
      ← integral_interval_sub_left (.of_forall_integrableOn_Ioc hint le_rfl hcxl)
        (.of_forall_integrableOn_Ioc hint le_rfl hcx)]
    field_simp
    ring

/-- **Karamata's theorem** for `ρ > -1`: if `U` is measurable, regularly varying with index
`ρ > -1` and integrable on every `(c, x]`, then `x ↦ ∫ t in c..x, U t` is regularly varying
with index `ρ + 1`. No sign condition on `U` is needed. -/
theorem IsRegularlyVarying.integral_of_neg_one_lt (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) (hint : ∀ x, IntegrableOn U (Ioc c x)) (hρ : -1 < ρ) :
    IsRegularlyVarying (ρ + 1) (fun x ↦ ∫ t in c..x, U t) := by
  refine h.integral_of_eventually_pos hU hint hρ.le ?_
  have hlim := tendsto_integral_div_mul_self h hU hint hρ
  filter_upwards [hlim.eventually (lt_mem_nhds (inv_pos.2 (by linarith : 0 < ρ + 1))),
    eventually_gt_atTop 0, h.eventually_pos] with x hx hx0 hUx
  have hW : 0 < x * U x := mul_pos hx0 hUx
  rwa [lt_div_iff₀ hW, zero_mul] at hx

/-- **Karamata's theorem**: if `U ≥ 0` on `(c, ∞)` is measurable, regularly varying with index
`ρ ≥ -1` and integrable on every `(c, x]`, then `x ↦ ∫ t in c..x, U t` is regularly varying
with index `ρ + 1`. -/
theorem IsRegularlyVarying.integral (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hint : ∀ x, IntegrableOn U (Ioc c x)) (hρ : -1 ≤ ρ) (h0 : ∀ x, c < x → 0 ≤ U x) :
    IsRegularlyVarying (ρ + 1) (fun x ↦ ∫ t in c..x, U t) := by
  refine h.integral_of_eventually_pos hU hint hρ ?_
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 h.eventually_pos
  have hii : ∀ {a b : ℝ}, c ≤ a → c ≤ b → IntervalIntegrable U volume a b :=
    .of_forall_integrableOn_Ioc hint
  filter_upwards [eventually_gt_atTop (max x₀ c)] with x hx
  set y := max x₀ c
  have hy : c ≤ y := le_max_right _ _
  rw [← integral_add_adjacent_intervals (hii le_rfl hy) (hii hy (hy.trans hx.le))]
  have h1 : 0 ≤ ∫ t in c..y, U t := by
    rw [intervalIntegral.integral_of_le hy]
    exact setIntegral_nonneg_of_ae_restrict
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ h0 t ht.1))
  have h2 : 0 < ∫ t in y..x, U t :=
    intervalIntegral_pos_of_pos_on (hii hy (hy.trans hx.le))
      (fun t ht ↦ hx₀ t ((le_max_left _ _).trans ht.1.le)) hx
  linarith

/-! ### Integrals over `(x, ∞)` -/

/-- A measurable function that is regularly varying with index `ρ < -1` is integrable on `(x, ∞)`
for all large `x`. -/
theorem IsRegularlyVarying.eventually_integrableOn_Ioi (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) (hρ : ρ < -1) : ∀ᶠ x in atTop, IntegrableOn U (Ioi x) := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (h.eventually_pos.and
    (h.eventually_rpow_le_and_le_rpow hU (by linarith : 0 < (-1 - ρ) / 2)))
  filter_upwards [eventually_ge_atTop x₀, eventually_gt_atTop 0] with x hx hx0
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : ρ + (-1 - ρ) / 2 < -1) hx0).mono'
    hU.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  obtain ⟨hpos, -, hle⟩ := hx₀ t (hx.trans (mem_Ioi.1 ht).le)
  rwa [Real.norm_of_nonneg hpos.le]

/-- The reciprocal form of `IsRegularlyVarying.tendsto_mul_div_integral_Ioi`, for `ρ < -1`. -/
private theorem tendsto_integral_Ioi_div_mul_self (h : IsRegularlyVarying ρ U) (hU : Measurable U)
    (hρ : ρ < -1) :
    Tendsto (fun x ↦ (∫ t in Ioi x, U t) / (x * U x)) atTop (𝓝 (-(ρ + 1))⁻¹) := by
  obtain ⟨x₀, hx₀, hpos, hpot⟩ :=
    h.potter_bound hU (by linarith : 0 < (-1 - ρ) / 2) one_lt_two
  have hlim : Tendsto (fun x ↦ ∫ s in Ioi 1, U (x * s) / U x) atTop
      (𝓝 (∫ s in Ioi (1 : ℝ), s ^ ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ 2 * s ^ (ρ + (-1 - ρ) / 2))
      (.of_forall fun x ↦ ((hU.comp (measurable_const_mul x)).div_const _).aestronglyMeasurable)
      ?_ ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 2)
      (ae_restrict_of_forall_mem measurableSet_Ioi
        fun s hs ↦ h.tendsto_div s (one_pos.trans hs))
    filter_upwards [eventually_ge_atTop x₀] with x hx
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
    have hx0 := hx₀.trans_le hx
    have hxs : x₀ ≤ x * s := hx.trans (le_mul_of_one_le_right hx0.le hs.le)
    rw [Real.norm_of_nonneg (div_pos (hpos _ hxs) (hpos x hx)).le]
    refine (hpot x (x * s) hx hxs).trans_eq ?_
    rw [mul_div_cancel_left₀ s hx0.ne',
      max_eq_left (Real.rpow_le_rpow_of_exponent_le hs.le (by linarith))]
  rw [integral_Ioi_rpow_of_lt hρ one_pos, Real.one_rpow, neg_div, one_div, ← inv_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hsubst : x * ∫ s in Ioi 1, U (x * s) = ∫ t in Ioi x, U t := by
    simpa only [smul_eq_mul, mul_one] using integral_comp_mul_left_Ioi' U 1 hx
  rw [MeasureTheory.integral_div, ← hsubst, mul_div_mul_left _ _ hx.ne']

/-- **Karamata's theorem** for integrals over `(x, ∞)`: if `U` is measurable and regularly varying
with index `ρ ≤ -1`, then `x * U x / ∫ t in Ioi x, U t → -(ρ + 1)`. If `ρ = -1` and `U` is not
integrable at `∞`, the integrals are `0` by convention, and so is the quotient. -/
theorem IsRegularlyVarying.tendsto_mul_div_integral_Ioi (h : IsRegularlyVarying ρ U)
    (hU : Measurable U) (hρ : ρ ≤ -1) :
    Tendsto (fun x ↦ x * U x / ∫ t in Ioi x, U t) atTop (𝓝 (-(ρ + 1))) := by
  rcases hρ.lt_or_eq with hρ | rfl
  · simpa only [inv_div, inv_inv] using (tendsto_integral_Ioi_div_mul_self h hU hρ).inv₀
      (inv_ne_zero (by linarith : -(ρ + 1) ≠ 0))
  · -- If `U` is integrable on `(x, ∞)`, its integral is at least the one over `[x, x * b]`, which
    -- is asymptotic to `log b * x * U x`, for every `b`.
    rw [neg_add_cancel, neg_zero, Metric.tendsto_nhds]
    intro ε hε
    have hb : 1 < Real.exp (2 / ε) := Real.one_lt_exp_iff.2 (by positivity)
    have hlim := h.tendsto_integral_div_mul hU one_pos (one_pos.trans hb)
    simp only [Real.rpow_neg_one] at hlim
    rw [integral_inv_of_pos one_pos (one_pos.trans hb), div_one, Real.log_exp] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds (by gcongr; norm_num : 1 / ε < 2 / ε)),
      eventually_forall_ge_atTop.2 h.eventually_pos, eventually_gt_atTop 0] with x hx hpos hx0
    have hW : 0 < x * U x := mul_pos hx0 (hpos x le_rfl)
    rw [Real.dist_eq, sub_zero]
    by_cases hint : IntegrableOn U (Ioi x)
    · rw [mul_one, lt_div_iff₀ hW, integral_of_le (le_mul_of_one_le_right hx0.le hb.le)] at hx
      have hV : 1 / ε * (x * U x) < ∫ t in Ioi x, U t :=
        hx.trans_le <| setIntegral_mono_set hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hpos t (mem_Ioi.1 ht).le).le)
          Ioc_subset_Ioi_self.eventuallySubset
      have hV0 : 0 < ∫ t in Ioi x, U t := lt_trans (by positivity) hV
      rw [abs_of_pos (div_pos hW hV0), div_lt_iff₀ hV0]
      rwa [one_div, inv_mul_lt_iff₀ hε] at hV
    · -- Otherwise the integral is `0` by convention, and so is the quotient.
      rwa [integral_undef hint, div_zero, abs_zero]

/-- If `U` is regularly varying with index `ρ` and integrable on `(x, ∞)` for large `x`, then
`x ↦ ∫ t in Ioi x, U t` is regularly varying with index `ρ + 1`. This includes the index `ρ = -1`.
For measurable `U` and `ρ < -1` integrability is automatic, see
`IsRegularlyVarying.eventually_integrableOn_Ioi`. -/
theorem IsRegularlyVarying.integral_Ioi (h : IsRegularlyVarying ρ U)
    (hint : ∀ᶠ x in atTop, IntegrableOn U (Ioi x)) :
    IsRegularlyVarying (ρ + 1) (fun x ↦ ∫ t in Ioi x, U t) := by
  have hV : ∀ᶠ x in atTop, 0 < ∫ t in Ioi x, U t := by
    filter_upwards [hint, eventually_forall_ge_atTop.2 h.eventually_pos] with x hx hpos
    exact setIntegral_pos_of_ae_pos (by simp) hx
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hpos t (mem_Ioi.1 ht).le)
  refine ⟨hV, fun l hl ↦ ?_⟩
  -- Integrate `U (t * l) / U t → l ^ ρ` over `t ∈ (x, ∞)`.
  have hlim : Tendsto (fun x ↦ (∫ t in Ioi x, U (t * l)) / ∫ t in Ioi x, U t) atTop
      (𝓝 (l ^ ρ)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hV, hint, (tendsto_id.atTop_mul_const hl).eventually hint,
      eventually_forall_ge_atTop.2 (h.eventually_pos.and
        (Metric.tendsto_nhds.1 (h.tendsto_div l hl) (ε / 2) (half_pos hε)))] with x hVx hx hxl hU
    have hx' : IntegrableOn (fun t ↦ U (t * l)) (Ioi x) :=
      (integrableOn_Ioi_comp_mul_right_iff U x hl).2 hxl
    have hle : ‖∫ t in Ioi x, (U (t * l) - l ^ ρ * U t)‖ ≤ ∫ t in Ioi x, ε / 2 * U t := by
      refine norm_integral_le_of_norm_le (hx.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      obtain ⟨hpos, hdist⟩ := hU t (mem_Ioi.1 ht).le
      rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hdist
      rw [Real.norm_eq_abs, mul_comm (l ^ ρ)]
      exact hdist.le
    rw [integral_sub hx' (hx.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, Real.norm_eq_abs, mul_comm (l ^ ρ)] at hle
    rw [Real.dist_eq, div_sub' hVx.ne', abs_div, abs_of_pos hVx, div_lt_iff₀ hVx]
    exact hle.trans_lt (by gcongr; exact half_lt_self hε)
  rw [Real.rpow_add_one hl.ne']
  refine (hlim.mul_const l).congr fun x ↦ ?_
  rw [integral_comp_mul_right_Ioi U x hl, smul_eq_mul]
  field_simp

/-- For a nondecreasing regularly varying function of index below one, integrating
`U z / z²` from `y` to any upper endpoint costs at most a constant times `U y / y`,
uniformly above any positive threshold where `U` is positive. -/
theorem IsRegularlyVarying.exists_setIntegral_div_sq_le_of_monotone
    (h : IsRegularlyVarying ρ U) (hU : Monotone U) {x₁ : ℝ} (hx₁ : 0 < x₁)
    (hpos : 0 < U x₁) (hρ : ρ < 1) :
    ∃ K > 0, ∀ y b : ℝ, x₁ ≤ y → (∫ z in Ioc y b, U z / z ^ 2) ≤ K * (U y / y) := by
  obtain ⟨β, hlo, hhi⟩ := exists_between hρ
  obtain ⟨C, hC, hbound⟩ := h.exists_forall_le_mul_rpow_mul_of_monotone hU hx₁ hpos hlo
  refine ⟨C / (1 - β), div_pos hC (sub_pos.mpr hhi), fun y b hy ↦ ?_⟩
  have hy' := hx₁.trans_le hy
  have hr : β - 2 < -1 := by linarith
  have hn := hpos.le.trans (hU hy)
  let A := C * U y / y ^ β
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hC.le hn) (by positivity)
  rcases le_or_gt y b with hab | hab
  · rw [← intervalIntegral.integral_of_le hab]
    refine (Real.le_norm_self _).trans <|
      (TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_rpow_of_lt_neg_one
        hr hy' hab hA ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      rw [Real.norm_of_nonneg (div_nonneg (hn.trans (hU hz.1.le)) (sq_nonneg _))]
      have hz' := hy'.trans hz.1
      refine (div_le_div_of_nonneg_right (hbound y z hy hz.1.le) (sq_nonneg z)).trans_eq ?_
      rw [Real.div_rpow hz'.le hy'.le, Real.rpow_sub hz' β 2, Real.rpow_two]
      unfold A
      ring
    · rw [show β - 2 + 1 = β - 1 by ring, Real.rpow_sub_one hy'.ne']
      unfold A
      have hne := sub_ne_zero.mpr hhi.ne
      field_simp
      ring
  · rw [Ioc_eq_empty_of_le hab.le, setIntegral_empty]
    exact mul_nonneg (div_pos hC (sub_pos.mpr hhi)).le (div_nonneg hn hy'.le)

end TauCeti
