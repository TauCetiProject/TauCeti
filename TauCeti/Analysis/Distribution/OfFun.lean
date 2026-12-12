/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Analysis.Distribution.Restriction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Regular distributions and scaling of the measure

Mathlib's regular distribution `Distribution.ofFun Ω f μ n` of a function `f` integrates test
functions against `f` for the measure `μ`. Multiplying the measure by a finite constant `c`
multiplies the distribution by `c` (`Distribution.ofFun_smul_measure`), whether or not `f` is
locally integrable. Two additive Haar measures differ by such a constant, so the regular
distributions of the same function for two Haar measures differ by their scalar factor
(`Distribution.ofFun_addHaar_eq_smul`). For a locally integrable
function, a continuous linear map of values commutes with forming its regular distribution
(`Distribution.mapCLM_ofFun`), and restricting its regular distribution to a smaller open set gives
the regular distribution there (`Distribution.restrictCLM_ofFun`).
-/

public section

open MeasureTheory TopologicalSpace
open scoped Distributions ENNReal NNReal

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- A continuous linear map of values commutes with viewing a locally integrable function as a
distribution. -/
theorem mapCLM_ofFun [CompleteSpace F] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (L : F →L[ℝ] G) {g : E → F}
    {μ : Measure E}
    (hg : LocallyIntegrableOn g Ω μ) :
    mapCLM L (ofFun Ω g μ n) = ofFun Ω (fun x ↦ L (g x)) μ n := by
  ext φ
  have hLg : LocallyIntegrableOn (fun x ↦ L (g x)) Ω μ := L.locallyIntegrableOn_comp hg
  rw [mapCLM_apply, ofFun_apply hg, ofFun_apply hLg,
    ← L.integral_comp_comm (φ.integrable_smul hg)]
  simp only [map_smul]

/-- Multiplying the measure by a finite constant multiplies a regular distribution by that
constant. -/
theorem ofFun_smul_measure (f : E → F) (μ : Measure E) (c : ℝ≥0) :
    ofFun Ω f ((c : ℝ≥0∞) • μ) n = (c : ℝ) • ofFun Ω f μ n := by
  by_cases hf : LocallyIntegrableOn f Ω μ
  · ext φ
    rw [smul_apply, ofFun_apply (hf.smul_measure ENNReal.coe_ne_top),
      ofFun_apply hf, integral_smul_measure, ENNReal.coe_toReal]
  rcases eq_or_ne c 0 with rfl | hc
  · ext φ
    simp [ofFun_apply_eq_ite]
  · rw [ofFun_eq_zero hf, smul_zero, ofFun_eq_zero fun h ↦ hf ?_]
    have h' := h.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hc))
    rwa [smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hc) ENNReal.coe_ne_top,
      one_smul] at h'

/-- The regular distributions of a function for two additive Haar measures `μ` and `ν` differ by
the scalar factor `addHaarScalarFactor μ ν`, which is positive
(`MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`). -/
theorem ofFun_addHaar_eq_smul [BorelSpace E] [FiniteDimensional ℝ E] (f : E → F)
    (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ofFun Ω f μ n = (Measure.addHaarScalarFactor μ ν : ℝ) • ofFun Ω f ν n := by
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ ν, ENNReal.smul_def]
  exact ofFun_smul_measure f ν _

/-- **Restriction of a regular distribution.** For a function `f` locally integrable on `Ω` and an
open set `Ω' ≤ Ω`, the restriction to `Ω'` of the regular distribution of `f` on `Ω` is the regular
distribution of `f` on `Ω'`. -/
theorem restrictCLM_ofFun {Ω' : Opens E} {f : E → F} {μ : Measure E} (hΩ' : Ω' ≤ Ω)
    (hf : LocallyIntegrableOn f Ω μ) :
    (restrictCLM (ofFun Ω f μ n) : 𝓓'^{n}(Ω', F)) = ofFun Ω' f μ n := by
  ext φ
  rw [restrictCLM_apply, ofFun_apply hf, ofFun_apply (hf.mono_set hΩ'),
    TestFunction.coe_monoCLM_of_le le_rfl hΩ']

end Distribution
