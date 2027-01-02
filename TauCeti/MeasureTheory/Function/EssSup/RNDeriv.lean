/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Function.EssSup.Map

/-!
# The essential supremum of a density

Let `μ ≪ ν` be measures such that `μ` has a Lebesgue decomposition with respect to `ν`, for
instance σ-finite measures. Then `μ` is dominated by `ν` times the essential supremum
`ess sup dμ/dν` of its density. This file records how this essential supremum behaves:

* `MeasureTheory.Measure.AbsolutelyContinuous.le_essSup_rnDeriv_smul`: `μ ≤ (ess sup dμ/dν) • ν`;
* `MeasureTheory.Measure.AbsolutelyContinuous.essSup_rnDeriv_ne_zero`: it is nonzero when `μ` is;
* `MeasurableEmbedding.essSup_rnDeriv_map`: if `μ` and `ν` are σ-finite and a measurable embedding
  `e` pushes `ν` forward to `c • ν'` with `0 < c < ∞`, then it multiplies the essential supremum of
  densities by `c`. An affine bijection of `ℝⁿ` of determinant `d` multiplies it by `|d|⁻¹`.

The density of the uniform measure of a set is treated in
`TauCeti.Probability.Distributions.Uniform.EssSup`.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace MeasureTheory.Measure.AbsolutelyContinuous

/-- An absolutely continuous measure is dominated by the reference measure times the essential
supremum of its density. If the reference measure is σ-finite, this is the least domination
constant: see `MeasureTheory.Measure.eLpNorm_rnDeriv_top_le_iff`. -/
theorem le_essSup_rnDeriv_smul {μ ν : Measure α} [μ.HaveLebesgueDecomposition ν] (h : μ ≪ ν) :
    μ ≤ essSup (μ.rnDeriv ν) ν • ν :=
  calc μ = ν.withDensity (μ.rnDeriv ν) := (withDensity_rnDeriv_eq μ ν h).symm
    _ ≤ ν.withDensity fun _ ↦ essSup (μ.rnDeriv ν) ν := withDensity_mono (ENNReal.ae_le_essSup _)
    _ = essSup (μ.rnDeriv ν) ν • ν := withDensity_const _

/-- The density of a nonzero absolutely continuous measure has a nonzero essential supremum. -/
theorem essSup_rnDeriv_ne_zero {μ ν : Measure α} [μ.HaveLebesgueDecomposition ν] (h : μ ≪ ν)
    (hμ : μ ≠ 0) : essSup (μ.rnDeriv ν) ν ≠ 0 := fun h0 ↦
  hμ (Measure.nonpos_iff_eq_zero'.1 (by simpa [h0] using h.le_essSup_rnDeriv_smul))

end MeasureTheory.Measure.AbsolutelyContinuous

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
