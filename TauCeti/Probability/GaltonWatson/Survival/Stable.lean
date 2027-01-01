/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.CriticalPGF
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Analysis.Asymptotics.Sum.Telescoping

/-!
# Survival of critical Galton–Watson processes with a power expansion at one

Let `ν` be an offspring law with generating function `f = pgf id ν`, and suppose that

`f(s) = s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`, with `α > 1` and `c ≠ 0`.

Then `ν` has mean one, `c > 0` and `α ≤ 2`, and a Galton–Watson process `Z` with offspring law `ν`
satisfies

`n ^ (1 / (α - 1)) P(Z n > 0) → ((α - 1) c) ^ (-1 / (α - 1))`.

For `α = 2` and `c = σ² / 2` this is Kolmogorov's estimate `n P(Z n > 0) → 2 / σ²` for a finite
variance `σ² > 0`. For `α < 2` the variance of `ν` is infinite. Kolmogorov's estimate
`MeasureTheory.Measure.IsGaltonWatson.tendsto_mul_measure_pos` then says that `n P(Z n > 0) → 0`,
and the theorem here gives the rate: the survival probability decays like `n ^ (-1 / (α - 1))`.

The survival probabilities `u n = P(Z n > 0) = 1 - f^[n] 0` decrease to `0` and satisfy
`u n - u (n + 1) = f(1 - u n) - (1 - u n) ∼ c u n ^ α`, so the increments of `u n ^ (-(α - 1))` tend
to `(α - 1) c`.

## Main results

* `TauCeti.Probability.offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow`: the expansion forces the
  offspring mean to be one.
* `TauCeti.Probability.evariance_eq_top_of_tendsto_pgf_sub_div_rpow`: for `1 < α < 2` it forces the
  variance to be infinite.
* `MeasureTheory.Measure.IsGaltonWatson.tendsto_rpow_mul_measureReal_pos`: the decay of the survival
  probability.

## References

* R. S. Slack, *A branching process with mean one and possibly infinite variance*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 9 (1968), 139–145.
* V. M. Zolotarev, *More exact statements of several theorems in the theory of branching processes*,
  Theory Probab. Appl. 2 (1957), 245–253.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {α c : ℝ}

/-- An offspring law whose generating function is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`,
with `α > 1`, has mean one. -/
theorem offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow (hα : 1 < α)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) :
    ν.offspringMean = 1 := by
  have hpow : Tendsto (fun s : ℝ ↦ (1 - s) ^ (α - 1)) (𝓝[<] 1) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ ↦ (1 - s) ^ (α - 1)) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    simpa [Real.zero_rpow (sub_pos.2 hα).ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s ↦ ENNReal.ofReal ((pgf id ν 1 - pgf id ν s) / (1 - s))) (𝓝[<] 1)
      (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal ((hν.mul hpow).const_sub 1)
    rw [mul_zero, sub_zero, ENNReal.ofReal_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < 1 - s := sub_pos.2 hs
    congr 1
    rw [Real.rpow_sub_one hs'.ne', pgf_one, probReal_univ]
    have := (Real.rpow_pos_of_pos hs' α).ne'
    field_simp
    ring
  rw [Measure.offspringMean_def]
  exact tendsto_nhds_unique (tendsto_ofReal_pgf_secant_nhdsLT_one ν) hlim

/-- The coefficient `c` of `(1 - s) ^ α` in the expansion is nonnegative, since a generating
function of mean one lies above the identity. -/
private theorem nonneg_of_tendsto_pgf_sub_div_rpow (hα : 1 < α)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) : 0 ≤ c := by
  refine ge_of_tendsto hν ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with s hs
  exact div_nonneg (sub_nonneg.2 (self_le_pgf_of_offspringMean_eq_one
    (offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow hα hν) ⟨hs.1.le, hs.2.le⟩))
    (Real.rpow_nonneg (sub_nonneg.2 hs.2.le) _)

/-- An offspring law whose generating function is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`,
with `1 < α < 2` and `c ≠ 0`, has infinite variance. -/
theorem evariance_eq_top_of_tendsto_pgf_sub_div_rpow (hα : α ∈ Ioo 1 2) (hc : c ≠ 0)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) :
    eVar[(fun k : ℕ ↦ (k : ℝ)); ν] = ∞ := by
  have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    simp only [Tendsto, Filter.map_subLeft_nhdsLT, sub_self, le_refl]
  have hlim : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ 2) (𝓝[<] 1) atTop := by
    have hpow := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 hα.2)).comp hsub
    have hc' : 0 < c := (nonneg_of_tendsto_pgf_sub_div_rpow hα.1 hν).lt_of_ne' hc
    refine (hν.pos_mul_atTop hc' hpow).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < 1 - s := sub_pos.2 hs
    rw [Function.comp_apply, Real.rpow_sub hs', Real.rpow_two]
    have := (Real.rpow_pos_of_pos hs' α).ne'
    field_simp
  have h := tendsto_nhds_unique (tendsto_ofReal_pgf_quadratic_of_offspringMean_eq_one
    (offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow hα.1 hν)) (ENNReal.tendsto_ofReal_nhds_top.2
      hlim)
  simpa [ENNReal.div_eq_top_iff] using h

/-- If the generating function `f` of an offspring law is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as
`s ↑ 1`, with `α > 1` and `c ≠ 0`, then
`n ^ (1 / (α - 1)) (1 - f^[n] 0) → ((α - 1) c) ^ (-1 / (α - 1))`. -/
theorem tendsto_rpow_mul_one_sub_iterate_pgf_zero (hα : 1 < α) (hc : c ≠ 0)
    (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)⁻¹ * (1 - (pgf id ν)^[n] 0)) atTop
      (𝓝 (((α - 1) * c) ^ (-(α - 1)⁻¹))) := by
  have hmean := offspringMean_eq_one_of_tendsto_pgf_sub_div_rpow hα hν
  -- The point mass at one has `f(s) = s`, which would force `c = 0`.
  have h1 : ν {1} ≠ 1 := fun h1 ↦ hc <| tendsto_nhds_unique hν <| by
    simp [pgf_apply_eq_self_of_measure_singleton_eq_one h1]
  have hlim := tendsto_iterate_pgf_zero_nhdsLT_one (hmean.trans_ne one_ne_zero) hmean.le h1
  refine Tendsto.rpow_inv_mul_of_sub_succ_div_rpow ((hν.comp hlim).congr fun n ↦ ?_)
    (sub_pos.2 hα) ((nonneg_of_tendsto_pgf_sub_div_rpow hα hν).lt_of_ne' hc)
    (.of_forall <| one_sub_iterate_pgf_zero_pos (hmean.trans_ne one_ne_zero))
  rw [Function.comp_apply, Function.iterate_succ_apply', sub_add_cancel, sub_sub_sub_cancel_left]

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {α c : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- **Survival of a critical Galton–Watson process with a power expansion at one.** If the
generating function of the offspring law is `s + c (1 - s) ^ α + o((1 - s) ^ α)` as `s ↑ 1`, with
`α > 1` and `c ≠ 0`, then `n ^ (1 / (α - 1)) P(Z n > 0) → ((α - 1) c) ^ (-1 / (α - 1))`. -/
theorem IsGaltonWatson.tendsto_rpow_mul_measureReal_pos (h : IsGaltonWatson ν Z μ) (hα : 1 < α)
    (hc : c ≠ 0) (hν : Tendsto (fun s ↦ (pgf id ν s - s) / (1 - s) ^ α) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)⁻¹ * μ.real {ω | 0 < Z n ω}) atTop
      (𝓝 (((α - 1) * c) ^ (-(α - 1)⁻¹))) := by
  simpa only [h.measureReal_pos] using tendsto_rpow_mul_one_sub_iterate_pgf_zero hα hc hν

end MeasureTheory.Measure
