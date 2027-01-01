/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Function.EssSup.Map
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# The essential supremum of a density

For measures `μ ≪ ν`, the essential supremum `ess sup dμ/dν` of the density of `μ` is the least
constant `c` with `μ ≤ c • ν`. This file records how it behaves:

* `MeasureTheory.Measure.le_essSup_rnDeriv_smul`: `μ ≤ (ess sup dμ/dν) • ν`;
* `MeasureTheory.Measure.essSup_rnDeriv_ne_zero`: it is nonzero when `μ` is;
* `MeasurableEmbedding.essSup_rnDeriv_map`: if a measurable embedding `e` pushes `ν` forward to
  `c • ν'`, then it multiplies the essential supremum of densities by `c`. An affine bijection of
  `ℝⁿ` of determinant `d` multiplies it by `|d|⁻¹`;
* `ProbabilityTheory.essSup_rnDeriv_cond`: the uniform probability measure `ν[|s]` on a set `s` has
  density of essential supremum `(ν s)⁻¹`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace MeasureTheory.Measure

/-- An absolutely continuous measure is dominated by the reference measure times the essential
supremum of its density. -/
theorem le_essSup_rnDeriv_smul {μ ν : Measure α} [SigmaFinite ν] [μ.HaveLebesgueDecomposition ν]
    (h : μ ≪ ν) : μ ≤ essSup (μ.rnDeriv ν) ν • ν := by
  refine (eLpNorm_rnDeriv_top_le_iff h).1 ?_
  rw [eLpNorm_exponent_top (μ.measurable_rnDeriv ν).aestronglyMeasurable]
  simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self, le_refl]

/-- The density of a nonzero absolutely continuous measure has a nonzero essential supremum. -/
theorem essSup_rnDeriv_ne_zero {μ ν : Measure α} [SigmaFinite ν] [μ.HaveLebesgueDecomposition ν]
    (h : μ ≪ ν) (hμ : μ ≠ 0) : essSup (μ.rnDeriv ν) ν ≠ 0 := fun h0 ↦
  hμ (Measure.nonpos_iff_eq_zero'.1 (by simpa [h0] using le_essSup_rnDeriv_smul h))

end MeasureTheory.Measure

/-- If a measurable embedding `e` pushes the reference measure `ν` forward to `c • ν'`, with
`0 < c < ∞`, then the density of `μ.map e` with respect to `ν'` has essential supremum `c` times
that of the density of `μ` with respect to `ν`. -/
theorem MeasurableEmbedding.essSup_rnDeriv_map {e : α → β} (he : MeasurableEmbedding e)
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] {ν' : Measure β} {c : ℝ≥0∞}
    (hc : c ≠ 0) (hc' : c ≠ ∞) (h : ν.map e = c • ν') :
    essSup ((μ.map e).rnDeriv ν') ν' = c * essSup (μ.rnDeriv ν) ν := by
  have : SigmaFinite (μ.map e) := he.sigmaFinite_map
  have : SigmaFinite (ν.map e) := he.sigmaFinite_map
  have : SigmaFinite ν' := by
    have hν' : ν' = c⁻¹.toNNReal • ν.map e := by
      rw [h, ← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hc), smul_smul,
        ENNReal.inv_mul_cancel hc hc', one_smul]
    rw [hν']
    infer_instance
  have h1 : (μ.map e).rnDeriv (c • ν') =ᵐ[ν'] c⁻¹ • (μ.map e).rnDeriv ν' :=
    Measure.rnDeriv_smul_right_of_ne_top' _ _ hc hc'
  have h2 : (μ.map e).rnDeriv ν' =ᵐ[ν'] fun y ↦ c * (μ.map e).rnDeriv (ν.map e) y := by
    filter_upwards [h1] with y hy
    rw [h, hy, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc hc', one_mul]
  rw [essSup_congr_ae h2, ENNReal.essSup_const_mul,
    ← he.essSup_comp_eq_of_map_eq_smul hc h, essSup_congr_ae (he.rnDeriv_map μ ν)]

/-- The uniform probability measure `ν[|s]` on a set `s` of nonzero measure has a density of
essential supremum `(ν s)⁻¹`. The set need not be measurable, and both sides vanish when its
measure is infinite. -/
theorem ProbabilityTheory.essSup_rnDeriv_cond {ν : Measure α} [SigmaFinite ν] {s : Set α}
    (h0 : ν s ≠ 0) : essSup (ν[|s].rnDeriv ν) ν = (ν s)⁻¹ := by
  rcases eq_or_ne (ν s) ∞ with htop | htop
  · have hzero : ν[|s] = 0 := by simp [ProbabilityTheory.cond, htop]
    rw [hzero, essSup_congr_ae (Measure.rnDeriv_zero ν), htop, ENNReal.inv_top]
    exact ENNReal.essSup_eq_zero_iff.2 (Filter.EventuallyEq.refl _ _)
  set t := toMeasurable ν s
  have ht : MeasurableSet t := measurableSet_toMeasurable ν s
  have hνt : ν t ≠ 0 := by rwa [measure_toMeasurable]
  have hdens : ν[|s] = ν.withDensity (t.indicator fun _ ↦ (ν s)⁻¹) := by
    rw [withDensity_indicator ht, withDensity_const, Measure.restrict_toMeasurable htop,
      ProbabilityTheory.cond]
  rw [hdens, essSup_congr_ae (Measure.rnDeriv_withDensity ν (measurable_const.indicator ht)),
    ENNReal.essSup_indicator_eq_essSup_restrict ht.nullMeasurableSet,
    essSup_const _ fun h ↦ hνt (Measure.restrict_eq_zero.1 h)]
