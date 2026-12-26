/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Tauberian
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# The Hardy–Littlewood–Karamata theorem for power series

Let `a n ≥ 0` be coefficients whose power series `∑ a n x ^ n` converges for `0 < x < 1`. The
Hardy–Littlewood–Karamata theorem says that the growth of the power series as `x ↑ 1` and the
growth of the partial sums `a 0 + ⋯ + a n` as `n → ∞` determine each other on the scale of
regularly varying functions: if `G` is measurable and regularly varying with index `ρ > -1`, then
for every real `c`,
`∑ a n x ^ n / G (1 / (1 - x)) → c` as `x ↑ 1` if and only if
`(a 0 + ⋯ + a n) / G n → c / Γ(1 + ρ)` as `n → ∞`.

The theorem is Karamata's Tauberian theorem for the measure `∑ a n δ_n` on `ℝ≥0`, whose Laplace
transform at `t > 0` is the power series at `e^{-t}` and whose mass function at `y ≥ 0` is the
partial sum up to `⌊y⌋₊`. Measurability of `G` enters through the uniform convergence theorem,
which lets `G` be compared at `1 / (1 - e^{-1/y})` and at `y`, and at `⌊y⌋₊` and at `y`.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_tsum_mul_pow_div_iff`: the theorem for a measurable
  regularly varying normalisation `G` with index `ρ > -1`.
* `TauCeti.tendsto_tsum_mul_pow_div_iff`: the theorem for the normalisation `x ^ ρ L x` with
  `L` measurable and slowly varying.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.13, p. 435.
* J. Korevaar, *Tauberian Theory: A Century of Developments*, Grundlehren der mathematischen
  Wissenschaften 329, Springer, 2004, Theorem I.7.4, p. 16, and Theorem IV.8.1, p. 193.
-/

public section

open Asymptotics Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {a : ℕ → ℝ}

/-- The measure `∑ a n δ_n` on `ℝ≥0`. -/
private noncomputable def coeffMeasure (a : ℕ → ℝ) : Measure ℝ≥0 :=
  Measure.sum fun n ↦ ENNReal.ofReal (a n) • Measure.dirac (n : ℝ≥0)

/-- Lower integrals against `∑ a n δ_n` are sums. -/
private theorem lintegral_coeffMeasure (a : ℕ → ℝ) (f : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ p, f p ∂coeffMeasure a = ∑' n, ENNReal.ofReal (a n) * f n := by
  simp only [coeffMeasure, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul]

/-- The Laplace transform of `∑ a n δ_n` at `t` is the power series of `a` at `e^{-t}`, when
that series converges. -/
private theorem integrable_and_laplaceTransform_coeffMeasure (ha : ∀ n, 0 ≤ a n) {t : ℝ}
    (hs : Summable fun n ↦ a n * exp (-t) ^ n) :
    Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) (coeffMeasure a) ∧
      laplaceTransform (coeffMeasure a) t = ∑' n, a n * exp (-t) ^ n := by
  have hnn (n : ℕ) : 0 ≤ a n * exp (-t) ^ n := mul_nonneg (ha n) (by positivity)
  have hlint : ∫⁻ p, ENNReal.ofReal (exp (-(t * p))) ∂coeffMeasure a =
      ENNReal.ofReal (∑' n, a n * exp (-t) ^ n) := by
    rw [lintegral_coeffMeasure, ENNReal.ofReal_tsum_of_nonneg hnn hs]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (ha n), ← exp_natCast_mul, NNReal.coe_natCast, mul_neg,
      mul_comm (n : ℝ) t]
  have hint : Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) (coeffMeasure a) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (exp_pos _).le)).2
      (hlint ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [laplaceTransform_apply, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ (exp_pos _).le) hint.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- The mass function of `∑ a n δ_n` at `y ≥ 0` is the partial sum of `a` up to `⌊y⌋₊`. -/
private theorem massFunction_coeffMeasure (ha : ∀ n, 0 ≤ a n) {y : ℝ} (hy : 0 ≤ y) :
    massFunction (coeffMeasure a) y = ∑ k ∈ Finset.range (⌊y⌋₊ + 1), a k := by
  have hmeas : MeasurableSet {p : ℝ≥0 | (p : ℝ) ≤ y} :=
    measurableSet_le (by fun_prop) measurable_const
  have hind (n : ℕ) : {p : ℝ≥0 | (p : ℝ) ≤ y}.indicator 1 (n : ℝ≥0) =
      if n ≤ ⌊y⌋₊ then (1 : ℝ≥0∞) else 0 := by
    simp only [indicator_apply, mem_ofPred_eq, NNReal.coe_natCast, Nat.le_floor_iff hy,
      Pi.one_apply]
  rw [massFunction_def, measureReal_def, ← lintegral_indicator_one hmeas,
    lintegral_coeffMeasure]
  simp only [hind, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_sum (s := Finset.range (⌊y⌋₊ + 1)) fun n hn ↦ ite_eq_right ?_,
    ENNReal.toReal_sum fun n _ ↦ ?_]
  · exact Finset.sum_congr rfl fun n hn ↦ by
      rw [ite_eq_left (Nat.lt_add_one_iff.1 (Finset.mem_range.1 hn)), ENNReal.toReal_ofReal (ha n)]
  · split_ifs <;> simp
  · exact fun h ↦ hn (Finset.mem_range.2 (Nat.lt_add_one_iff.2 h))

/-- The substitution `x = e^{-1/y}` turns `x ↑ 1` into `y → ∞`; when `G (1 / (1 - e^{-1/y}))` is
asymptotic to `G y`, the normalisations `G (1 / (1 - x))` and `G y` are then interchangeable. -/
private theorem tendsto_div_comp_inv_one_sub_iff {G P : ℝ → ℝ} {c : ℝ}
    (hG : (fun y ↦ G (1 - exp (-y⁻¹))⁻¹) ~[atTop] G) :
    Tendsto (fun x ↦ P x / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c) ↔
      Tendsto (fun y ↦ P (exp (-y⁻¹)) / G y) atTop (𝓝 c) := by
  have he : Tendsto (fun y ↦ exp (-y⁻¹)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun y : ℝ ↦ -y⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
      simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp h0
    · filter_upwards [eventually_gt_atTop 0] with y hy
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 hy))
  have hl : Tendsto (fun x ↦ -(log x)⁻¹) (𝓝[<] 1) atTop := by
    have hlog : Tendsto (fun x ↦ -log x) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).neg
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
        exact neg_pos.2 (log_neg hx.1 hx.2)
    exact (tendsto_inv_nhdsGT_zero.comp hlog).congr fun _ ↦ inv_neg
  have key := (IsEquivalent.refl (u := fun y ↦ P (exp (-y⁻¹)))).div hG |>.tendsto_nhds_iff
    (c := c)
  simp only [Pi.div_def] at key
  rw [← key]
  refine ⟨fun h ↦ h.comp he, fun h ↦ (h.comp hl).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  simp only [Function.comp_apply, inv_neg, neg_neg, inv_inv, exp_log hx.1]

/-- **The Hardy–Littlewood–Karamata theorem.** Let `a n ≥ 0` with `∑ a n x ^ n` convergent for
`0 < x < 1`, and let `G` be measurable and regularly varying with index `ρ > -1`. Then, for every
real `c`, `∑ a n x ^ n / G (1 / (1 - x)) → c` as `x ↑ 1` if and only if
`(a 0 + ⋯ + a n) / G n → c / Γ(1 + ρ)` as `n → ∞`. -/
theorem IsRegularlyVarying.tendsto_tsum_mul_pow_div_iff {ρ : ℝ} {G : ℝ → ℝ}
    (hGm : Measurable G) (hG : IsRegularlyVarying ρ G) (hρ : -1 < ρ) (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n) (c : ℝ) :
    Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c) ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) / G n) atTop
        (𝓝 (c / Gamma (1 + ρ))) := by
  have hs {t : ℝ} (ht : 0 < t) : Summable fun n ↦ a n * exp (-t) ^ n :=
    hsum _ ⟨exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)⟩
  have hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(t * p))) (coeffMeasure a) :=
    fun t ht ↦ (integrable_and_laplaceTransform_coeffMeasure ha (hs ht)).1
  -- `(1 - e^{-1/y})⁻¹ / y → 1`, from the derivative of `exp` at `0`.
  have hratio : Tendsto (fun y ↦ (1 - exp (-y⁻¹))⁻¹ / y) atTop (𝓝 1) := by
    have hd := ((tendsto_exp_mul_sub_one_div (-1)).comp
      (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0))).neg.inv₀ (by norm_num)
    rw [neg_neg, inv_one] at hd
    refine hd.congr fun y ↦ ?_
    simp only [Function.comp_apply, neg_one_mul, ← neg_mul, neg_sub, mul_inv, div_eq_mul_inv,
      inv_inv]
  have hequiv : (fun y ↦ G (1 - exp (-y⁻¹))⁻¹) ~[atTop] G := isEquivalent_of_tendsto_one <| by
    simpa [Pi.div_def] using hG.tendsto_div_of_tendsto_div hGm one_pos tendsto_id hratio
  rw [tendsto_div_comp_inv_one_sub_iff hequiv, ← hG.tendsto_comp_natFloor_div_iff hGm]
  convert hG.tendsto_laplaceTransform_inv_div_iff hρ hμ using 1 <;> refine tendsto_congr' ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy
    rw [(integrable_and_laplaceTransform_coeffMeasure ha (hs (inv_pos.2 hy))).2]
  · filter_upwards [eventually_ge_atTop 0] with y hy
    rw [massFunction_coeffMeasure ha hy]

/-- **The Hardy–Littlewood–Karamata theorem for power series.** Let `a n ≥ 0` with `∑ a n x ^ n`
convergent for `0 < x < 1`, let `ρ > -1`, and let `L` be measurable and slowly varying. Then, for
every real `c`, `∑ a n x ^ n / ((1 - x) ^ (-ρ) L (1 / (1 - x))) → c` as `x ↑ 1` if and only if
`(a 0 + ⋯ + a n) / (n ^ ρ L n) → c / Γ(1 + ρ)` as `n → ∞`. -/
theorem tendsto_tsum_mul_pow_div_iff (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n) {ρ : ℝ} (hρ : -1 < ρ)
    {L : ℝ → ℝ} (hLm : Measurable L) (hL : IsRegularlyVarying 0 L) (c : ℝ) :
    Tendsto (fun x ↦ (∑' n, a n * x ^ n) / ((1 - x) ^ (-ρ) * L (1 - x)⁻¹)) (𝓝[<] 1) (𝓝 c) ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) / ((n : ℝ) ^ ρ * L n)) atTop
        (𝓝 (c / Gamma (1 + ρ))) := by
  have hG : IsRegularlyVarying ρ fun x ↦ x ^ ρ * L x := by
    simpa using (isRegularlyVarying_rpow ρ).mul hL
  rw [← hG.tendsto_tsum_mul_pow_div_iff (by fun_prop) hρ ha hsum c]
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [inv_rpow (sub_pos.2 hx.2).le, rpow_neg (sub_pos.2 hx.2).le]

end TauCeti
