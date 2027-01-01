/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Wp
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.DifferentialForm.Leibniz

/-!
# Scalar multiplication of Sobolev differential forms

The weak Leibniz rule gives a product in `WpForm` when the smooth scalar factor and its
derivative are essentially bounded. In particular, this allows localization by smooth cutoffs.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff ENNReal

namespace TauCeti.WpForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {Ω : Opens V} {k : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Multiplication by a smooth scalar function with essentially bounded value and derivative
preserves the Sobolev space of forms. The second component is given by the Leibniz rule. -/
theorem exists_value_extDeriv_ae_eq_smul [IsFiniteMeasureOnCompacts μ]
    (v : WpForm μ Ω p k) {ζ : V → ℝ} (hζ : ContDiffOn ℝ ∞ ζ Ω)
    (hb : MemLp ζ ⊤ (μ.restrict Ω)) (hd : MemLp (fderiv ℝ ζ) ⊤ (μ.restrict Ω)) :
    ∃ b : WpForm μ Ω p k, value b =ᵐ[μ.restrict Ω] (fun x ↦ ζ x • value v x) ∧
      extDeriv b =ᵐ[μ.restrict Ω] fun x ↦ ζ x • extDeriv v x +
        Covector.toCovector (alternatizeUncurryFin
          ((fderiv ℝ ζ x).smulRight (value v x).ofCovector)) := by
  -- Cache the operator-space instances as in HasWeakExtDerivOn.contDiffOn_smul.
  let : NormedAddCommGroup (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  have hv := hb.smul (r := p) (Lp.memLp (value v))
  have hdv := hb.smul (r := p) (Lp.memLp (extDeriv v))
  have hprod := (smulRightL ℝ ℝ ℝ V (V [⋀^Fin k]→L[ℝ] ℝ)).memLp_of_bilin p hd
    ((Covector.ofCovectorL V k).toContinuousLinearMap.comp_memLp (value v))
  have hterm := hprod.continuousLinearMap_comp
    ((Covector.ofCovectorL V (k + 1)).symm.toContinuousLinearMap.comp
      (alternatizeUncurryFinCLM ℝ V ℝ))
  have hw : MemLp (fun x ↦ ζ x • extDeriv v x +
      Covector.toCovector (alternatizeUncurryFin
        ((fderiv ℝ ζ x).smulRight (value v x).ofCovector))) p (μ.restrict Ω) := by
    simpa [Pi.add_def, Function.comp_def] using hdv.add hterm
  have h := (hasWeakExtDerivOn v).contDiffOn_smul hζ
  refine ⟨mk (hv.toLp _) (hw.toLp _) ((h.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv
    hw.coeFn_toLp.symm), ?_, ?_⟩
  · rw [value_mk]
    exact hv.coeFn_toLp
  · rw [extDeriv_mk]
    exact hw.coeFn_toLp

end TauCeti.WpForm
