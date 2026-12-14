/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.Basic

/-!
# Monotone tests for the usual stochastic order

The usual stochastic order of real probability laws is equivalent to comparison of the
expectations of all integrable nondecreasing real functions. For two laws in this order,
equality of expectations for a single strictly increasing test function identifies the laws.
In particular a real random variable whose tail probabilities `P {τ ≤ Z}` are dominated by those
under a second probability measure has the smaller expectation.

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

section Tail

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

/-- **Expectations from a comparison of tails.** If a real random variable `Z`, integrable under
two probability measures `P` and `Q`, satisfies `P {τ ≤ Z} ≤ Q {τ ≤ Z}` for every real `τ`, then
its expectation under `P` is at most its expectation under `Q`. -/
theorem integral_le_integral_of_forall_measureReal_le {Z : X → ℝ} (hP : Integrable Z P)
    (hQ : Integrable Z Q) (h : ∀ τ, P.real {x | τ ≤ Z x} ≤ Q.real {x | τ ≤ Z x}) :
    ∫ x, Z x ∂P ≤ ∫ x, Z x ∂Q := by
  have hIio (R : Measure X) [IsProbabilityMeasure R] (hR : AEMeasurable Z R) (τ : ℝ) :
      (R.map Z).real (Iio τ) = 1 - R.real {x | τ ≤ Z x} := by
    rw [← compl_Ici, probReal_compl_eq_one_sub measurableSet_Ici,
      map_measureReal_apply_of_aemeasurable hR measurableSet_Ici]
    rfl
  -- The law of `Z` under `P` is below its law under `Q` in the usual stochastic order: the
  -- comparison of the probabilities of `{Z < τ}` passes to `{Z ≤ y}` by right continuity.
  have hcdf (y : ℝ) : cdf (Q.map Z) y ≤ cdf (P.map Z) y := by
    refine ge_of_tendsto (((cdf _).right_continuous y).mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun τ (hτ : y < τ) ↦ ?_)
    rw [cdf_eq_real, cdf_eq_real]
    calc (Q.map Z).real (Iic y) ≤ (Q.map Z).real (Iio τ) := measureReal_mono (Iic_subset_Iio.2 hτ)
      _ ≤ (P.map Z).real (Iio τ) := by
        rw [hIio Q hQ.aemeasurable, hIio P hP.aemeasurable]
        linarith [h τ]
      _ ≤ (P.map Z).real (Iic τ) := measureReal_mono Iio_subset_Iic_self
  have hmap (R : Measure X) (hR : Integrable Z R) : Integrable (fun x : ℝ ↦ x) (R.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hR.aemeasurable).2 hR
  calc ∫ x, Z x ∂P = ∫ x, x ∂P.map Z := (integral_map hP.aemeasurable aestronglyMeasurable_id).symm
    _ ≤ ∫ x, x ∂Q.map Z :=
      cdf_le_iff_integral_le_of_monotone.1 hcdf (fun x ↦ x) monotone_id (hmap P hP) (hmap Q hQ)
    _ = ∫ x, Z x ∂Q := integral_map hQ.aemeasurable aestronglyMeasurable_id

end Tail

end MeasureTheory.Measure
