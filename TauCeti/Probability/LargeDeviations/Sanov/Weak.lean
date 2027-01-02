/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence
public import TauCeti.Probability.LargeDeviations.Weak

import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.Data.EReal.Supremum
import TauCeti.InformationTheory.KullbackLeibler.CompactSublevel
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.LargeDeviations.EntropyLowerBound
import TauCeti.Probability.LargeDeviations.ExponentialChebyshev

/-!
# The weak form of Sanov's theorem

Let `μ` be a probability measure on a space `E`, and consider the law of the empirical measure of
`n + 1` independent observations with law `μ`, the image of the product measure `μ ^ (n + 1)` under
`empiricalMeasureOfFintype`. This file proves, on a pseudometrizable space `E` with its Borel
σ-algebra, that these laws satisfy a *weak* large deviation principle at speed `n + 1` in the weak
topology of `ProbabilityMeasure E`, and that the rate function `ν ↦ klDiv ν μ` is good. Neither
separability nor completeness of `E` is needed. If `E` is moreover compact and metrizable, then so
is the space of probability measures, and `HasWeakLDP.hasLDP_of_compactSpace` gives the full
principle.

For the upper bound on compact sets, the exponential Chebyshev bound is applied to the integrals
`ν ↦ ∫ f dν` of bounded continuous functions `f`. Their exponential moments under the law of the
empirical measure are exactly `(∫ exp f dμ) ^ (n + 1)`, and the supremum over `f` of
`∫ f dν - log ∫ exp f dμ` is `klDiv ν μ` by the Donsker–Varadhan formula. The lower bound on open
sets holds on every topological space with measurable open sets. At `ν` it changes the measure from
`μ ^ (n + 1)` to `ν ^ (n + 1)`, at the cost `klDiv (ν ^ (n + 1)) (μ ^ (n + 1)) = (n + 1) klDiv ν μ`,
and uses that the empirical measures of samples from `ν` concentrate at `ν`.

## Main results

* `TauCeti.Probability.isGoodRateFunction_klDiv`: relative entropy is a good rate function.
* `TauCeti.Probability.neg_biInf_klDiv_le_liminf_empiricalMeasureOfFintype`: the lower bound on
  open sets.
* `TauCeti.Probability.limsup_empiricalMeasureOfFintype_le_neg_biInf_klDiv`: the upper bound on
  compact sets.
* `TauCeti.Probability.hasWeakLDP_empiricalMeasureOfFintype`: the weak large deviation principle.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Theorem 6.2.10.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021), Theorem 24.15.

The lower bound and the use of the variational formula follow B. Braams, `lean-CKMA`,
<https://github.com/bjbraams/lean-CKMA>, file `CKMA/Probability/LargeDeviations/Sanov.lean`.
-/

public section

open Filter Topology MeasureTheory InformationTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.Probability

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E]

/-- **Relative entropy is a good rate function.** For a finite measure `μ` on a pseudometrizable
space with its Borel σ-algebra, `ν ↦ klDiv ν μ` is lower semicontinuous on the space of probability
measures, with compact sublevel sets at finite levels. -/
theorem isGoodRateFunction_klDiv [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] :
    IsGoodRateFunction fun ν : ProbabilityMeasure E ↦ klDiv (ν : Measure E) μ where
  lowerSemicontinuous :=
    let μ' : FiniteMeasure E := ⟨μ, inferInstance⟩
    lowerSemicontinuous_klDiv_finiteMeasure.comp
      (ProbabilityMeasure.toFiniteMeasure_continuous.prodMk (continuous_const (y := μ')))
  isCompact_sublevel _ hα := isCompact_setOf_klDiv_le μ hα

/-- **The lower bound in Sanov's theorem.** On a topological space with measurable open sets, let
`μ` be a probability measure. For every open set `G` of probability measures, the laws of the
empirical measures of `n + 1` independent observations with law `μ` give `G` a mass of lower
exponential rate at least `-inf_{ν ∈ G} klDiv ν μ` at speed `n + 1`. -/
theorem neg_biInf_klDiv_le_liminf_empiricalMeasureOfFintype [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {G : Set (ProbabilityMeasure E)} (hG : IsOpen G) :
    -((⨅ ν ∈ G, klDiv (ν : Measure E) μ : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log
        ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype G)) atTop := by
  refine TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun ν hν ↦ ?_
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine (neg_le_liminf_coe_mul_log_measure_of_klDiv hε.isBoundedUnder_le
    (P := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ (ν : Measure E))
    (Q := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
    (tendsto_pi_empiricalMeasureOfFintype_preimage_nhds ν (hG.mem_nhds hν)) ?_).trans
      (ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦
        Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable G))
  refine (limsup_congr (.of_forall fun n ↦ ?_)).trans_le (limsup_const _).le
  rw [Measure.klDiv_pi_const, ENNReal.coe_inv (by positivity), ENNReal.coe_natCast,
    ENNReal.inv_mul_cancel_left (by simp) (by simp)]

/-- **The upper bound in Sanov's theorem on compact sets.** Let `μ` be a probability measure on a
pseudometrizable space with its Borel σ-algebra. For every compact set `K` of probability measures,
the laws of the empirical measures of `n + 1` independent observations with law `μ` give `K` a mass
of upper exponential rate at most `-inf_{ν ∈ K} klDiv ν μ` at speed `n + 1`. -/
theorem limsup_empiricalMeasureOfFintype_le_neg_biInf_klDiv
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {K : Set (ProbabilityMeasure E)} (hK : IsCompact K) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ENNReal.log
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype K)) atTop ≤
      -((⨅ ν ∈ K, klDiv (ν : Measure E) μ : ℝ≥0∞) : EReal) := by
  have hm (f : E →ᵇ ℝ) : Measurable fun ν : ProbabilityMeasure E ↦ ∫ x, f x ∂(ν : Measure E) :=
    f.continuous.stronglyMeasurable.integral_probabilityMeasure.measurable
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hint (f : E →ᵇ ℝ) : Integrable (fun x ↦ Real.exp (f x)) μ :=
    .of_bound f.continuous.rexp.measurable.aestronglyMeasurable (Real.exp ‖f‖) <|
      ae_of_all _ fun x ↦ by simpa using (le_abs_self _).trans (f.norm_coe_le_norm x)
  -- The exponential moments of `ν ↦ ∫ f dν` are powers of `∫ exp f dμ`.
  have hmoment (f : E →ᵇ ℝ) (n : ℕ) : ∫⁻ x, ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) *
      ∫ y, f y ∂(empiricalMeasureOfFintype x : Measure E))) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      ENNReal.ofReal (∫ y, Real.exp (f y) ∂μ) ^ (n + 1) := by
    have hf : Measurable fun y ↦ ENNReal.ofReal (Real.exp (f y)) :=
      f.continuous.rexp.measurable.ennreal_ofReal
    rw [ofReal_integral_eq_lintegral_ofReal (hint f) (ae_of_all _ fun x ↦ (Real.exp_pos _).le),
      ← Fin.prod_const, ← lintegral_fintype_prod_eq_prod (fun _ ↦ μ) fun _ ↦ hf]
    refine lintegral_congr fun x ↦ ?_
    rw [integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable, Fintype.card_fin,
      smul_eq_mul, mul_inv_cancel_left₀ (by positivity), Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine (limsup_coe_mul_log_measure_le_of_isCompact_of_aemeasurable hε
    (.of_forall fun n ↦ by positivity)
    (fun (f : E →ᵇ ℝ) (ν : ProbabilityMeasure E) ↦ ∫ x, f x ∂(ν : Measure E))
    (fun f ↦ (ProbabilityMeasure.continuous_integral f).lowerSemicontinuous)
    (fun f ↦ .of_forall fun _ ↦ (hm f).aemeasurable)
    (fun f ↦ Real.log (∫ x, Real.exp (f x) ∂μ)) (fun f ↦ ?_) hK).trans ?_
  · -- Hence the scaled logarithmic exponential moments do not depend on `n`.
    refine (limsup_congr (.of_forall fun n ↦ ?_)).trans_le (limsup_const _).le
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul, mul_comm _ ((n + 1 : ℕ) : ℝ)]
    rw [lintegral_map (((hm f).const_mul _).exp.ennreal_ofReal)
      measurable_empiricalMeasureOfFintype, hmoment, ENNReal.log_pow, ← EReal.coe_coe_eq_natCast,
      EReal.coe_inv_mul_cancel_left hn, ENNReal.log_ofReal_of_pos (integral_exp_pos (hint f))]
  · -- The supremum over `f` is the relative entropy.
    simp_rw [← EReal.coe_sub]
    refine EReal.neg_le_neg_iff.2 (le_iInf₂ fun ν hν ↦ ?_)
    rw [← EReal.coe_iSup_ofReal (le_iSup_of_le 0 (by simp)),
      ← klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hν)

/-- **Sanov's theorem, weak form.** Let `μ` be a probability measure on a pseudometrizable space `E`
with its Borel σ-algebra. The laws of the empirical measures of `n + 1` independent observations
with law `μ` satisfy a weak large deviation principle at speed `n + 1`, with the relative entropy
`ν ↦ klDiv ν μ` as rate function: the lower bound holds on open sets of probability measures and
the upper bound on compact ones. -/
theorem hasWeakLDP_empiricalMeasureOfFintype [TopologicalSpace.PseudoMetrizableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    HasWeakLDP atTop (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype)
      fun ν : ProbabilityMeasure E ↦ klDiv (ν : Measure E) μ :=
  ⟨(isGoodRateFunction_klDiv μ).lowerSemicontinuous,
    fun _ hG ↦ neg_biInf_klDiv_le_liminf_empiricalMeasureOfFintype μ hG,
    fun _ hK ↦ limsup_empiricalMeasureOfFintype_le_neg_biInf_klDiv μ hK⟩

end TauCeti.Probability
