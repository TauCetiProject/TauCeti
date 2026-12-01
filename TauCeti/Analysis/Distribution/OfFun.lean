/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Regular distributions: scaling of the measure and local determination

Mathlib's regular distribution `Distribution.ofFun Ω f μ n` of a function `f` integrates test
functions against `f` for the measure `μ`. Multiplying the measure by a finite constant `c`
multiplies the distribution by `c` (`Distribution.ofFun_smul_measure`), whether or not `f` is
locally integrable. Two additive Haar measures differ by such a constant, so this compares the
regular distributions of the same function for two Haar measures. For a locally integrable
function, a continuous linear map of values commutes with forming its regular distribution
(`Distribution.mapCLM_ofFun`).

On an open set `B ⊆ Ω`, the test functions supported in `B` determine a function continuous on
`B` pointwise there (`Distribution.eqOn_of_forall_ofFun_apply_eq`): this is the local form of
Mathlib's injectivity `Distribution.ofFun_injective`, upgraded from almost everywhere to
everywhere by continuity.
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

section EqOn

variable [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace F] {μ : Measure E}
  [μ.IsOpenPosMeasure]

/-- **Regular distributions determine continuous functions on open sets.** Let `f` and `g` be
locally integrable on `Ω` and continuous on an open set `B ⊆ Ω`. If, on the test functions
supported in `B`, the regular distribution of `f` is integration against `g`, then `f = g` on
`B`. -/
theorem eqOn_of_forall_ofFun_apply_eq {f g : E → F} {B : Set E} (hB : IsOpen B) (hBΩ : B ⊆ Ω)
    (hf : LocallyIntegrableOn f Ω μ) (hg : LocallyIntegrableOn g Ω μ) (hfB : ContinuousOn f B)
    (hgB : ContinuousOn g B)
    (h : ∀ ψ : 𝓓^{n}(Ω, ℝ), tsupport ψ ⊆ B → ofFun Ω f μ n ψ = ∫ y, ψ y • g y ∂μ) :
    Set.EqOn f g B := by
  have hae := hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hf.mono_set hBΩ).sub (hg.mono_set hBΩ)) fun ψ hψ hψc hψB ↦ by
      let ψ' : 𝓓^{n}(Ω, ℝ) := ⟨ψ, hψ.of_le (mod_cast le_top), hψc, hψB.trans hBΩ⟩
      have h1 := h ψ' hψB
      rw [ofFun_apply hf] at h1
      simp_rw [Pi.sub_apply, smul_sub]
      exact (integral_sub (ψ'.integrable_smul hf) (ψ'.integrable_smul hg)).trans
        (sub_eq_zero.2 h1)
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hB hfB hgB
  rw [Filter.EventuallyEq, ae_restrict_iff' hB.measurableSet]
  filter_upwards [hae] with y hy hyB using sub_eq_zero.1 (hy hyB)

end EqOn

end Distribution
