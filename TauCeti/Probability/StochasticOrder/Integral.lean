/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Basic
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Monotone tests for the usual stochastic order

The usual stochastic order of real probability laws is equivalent to comparison of the
expectations of all integrable nondecreasing real functions. For two laws in this order,
equality of expectations for a single strictly increasing test function identifies the laws.
In particular, if real random variables `Z` and `W`, integrable under probability measures `P` and
`Q` respectively, have tail probabilities `P {τ ≤ Z} ≤ Q {τ ≤ W}` for every real `τ`, then the
expectation of `Z` under `P` is at most the expectation of `W` under `Q`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (1.A.7) and Theorem 1.A.8.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The usual stochastic order is equivalent to comparison of expectations of all nondecreasing
real functions integrable under both laws. -/
theorem cdf_le_iff_integral_le_of_monotone :
    (∀ x, cdf ν x ≤ cdf μ x) ↔
      ∀ φ : ℝ → ℝ, Monotone φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  constructor
  · intro h φ hφ hφμ hφν
    obtain ⟨π, hπ, hle⟩ := (exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν).2 h
    rw [← hπ.integral_comp_fst hφμ.aestronglyMeasurable,
      ← hπ.integral_comp_snd hφν.aestronglyMeasurable]
    apply integral_mono_ae (hπ.integrable_comp_fst hφμ) (hπ.integrable_comp_snd hφν)
    filter_upwards [hle] with z hz using hφ hz
  · intro h x
    classical
    have hmono : Monotone ((Ioi x).indicator (fun _ ↦ (1 : ℝ))) := by
      intro a b hab
      by_cases ha : x < a
      · simp [ha, ha.trans_le hab]
      · simp [ha, indicator_nonneg]
    apply (sub_le_sub_iff_left (1 : ℝ)).mp
    simpa only [integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one,
      measureReal_Ioi_eq_one_sub_cdf] using
      h _ hmono ((integrable_const _).indicator measurableSet_Ioi)
        ((integrable_const _).indicator measurableSet_Ioi)

/-- Two real laws in the usual stochastic order coincide if one strictly increasing function,
integrable under both laws, has the same expectation under each. -/
theorem eq_of_cdf_le_of_integral_eq (h : ∀ x, cdf ν x ≤ cdf μ x) {g : ℝ → ℝ} (hg : StrictMono g)
    (hgμ : Integrable g μ) (hgν : Integrable g ν) (heq : ∫ x, g x ∂μ = ∫ x, g x ∂ν) :
    μ = ν := by
  obtain ⟨π, hπ, hle⟩ := (exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν).2 h
  have hgle : (fun z : ℝ × ℝ ↦ g z.1) ≤ᵐ[π] fun z ↦ g z.2 :=
    hle.mono fun _ hz ↦ hg.monotone hz
  have hgeq := (integral_eq_iff_of_ae_le (hπ.integrable_comp_fst hgμ)
    (hπ.integrable_comp_snd hgν) hgle).1 (by
      rwa [hπ.integral_comp_fst hgμ.aestronglyMeasurable,
        hπ.integral_comp_snd hgν.aestronglyMeasurable])
  rw [← hπ.measurePreserving_fst.map_eq, ← hπ.measurePreserving_snd.map_eq]
  exact Measure.map_congr (hgeq.mono fun _ hz ↦ hg.injective hz)

end MeasureTheory.Measure

namespace MeasureTheory.Integrable

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {Q : Measure Y}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **Expectations from a comparison of tails.** If real random variables `Z` and `W`, integrable
under probability measures `P` and `Q` respectively, satisfy `P {τ ≤ Z} ≤ Q {τ ≤ W}` for every
real `τ`, then the expectation of `Z` under `P` is at most the expectation of `W` under `Q`. -/
theorem integral_le_integral_of_forall_measureReal_le {Z : X → ℝ} {W : Y → ℝ}
    (hZ : Integrable Z P) (hW : Integrable W Q)
    (h : ∀ τ, P.real {x | τ ≤ Z x} ≤ Q.real {y | τ ≤ W y}) :
    ∫ x, Z x ∂P ≤ ∫ y, W y ∂Q := by
  have hlaw (τ : ℝ) : (P.map Z).real (Ici τ) ≤ (Q.map W).real (Ici τ) := by
    rw [map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ici,
      map_measureReal_apply_of_aemeasurable hW.aemeasurable measurableSet_Ici]
    exact h τ
  -- The law of `Z` is below the law of `W` in the usual stochastic order: the comparison of the
  -- probabilities of the open rays `(-∞, τ)` passes to `(-∞, y]` as `τ → y⁺`.
  have hcdf (y : ℝ) : cdf (Q.map W) y ≤ cdf (P.map Z) y := by
    rw [cdf_eq_real, cdf_eq_real]
    refine le_of_tendsto_of_tendsto' (tendsto_measureReal_Iio_nhdsGT y)
      (tendsto_measureReal_Iio_nhdsGT y) fun τ ↦ ?_
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici,
      probReal_compl_eq_one_sub measurableSet_Ici]
    linarith [hlaw τ]
  calc ∫ x, Z x ∂P = ∫ x, x ∂P.map Z := (integral_map hZ.aemeasurable aestronglyMeasurable_id).symm
    _ ≤ ∫ x, x ∂Q.map W :=
      Measure.cdf_le_iff_integral_le_of_monotone.1 hcdf (fun x ↦ x) monotone_id
        ((integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).2 hZ)
        ((integrable_map_measure aestronglyMeasurable_id hW.aemeasurable).2 hW)
    _ = ∫ y, W y ∂Q := integral_map hW.aemeasurable aestronglyMeasurable_id

end MeasureTheory.Integrable
