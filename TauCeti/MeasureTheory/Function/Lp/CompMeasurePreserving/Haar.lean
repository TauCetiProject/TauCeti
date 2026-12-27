/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure

/-!
# Pullback of Haar Lᵖ spaces

A topological additive isomorphism transports Haar measure up to scale. Combining
`MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv` with `MeasureTheory.Lp.smulMeasureₗᵢ`
gives the normalization needed to compare unitary models in different coordinates.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- If `ν.map d.symm = c • μ`, pullback along `d` multiplied by `c ^ p.toReal⁻¹`
is an isometric isomorphism of the corresponding Haar Lᵖ spaces. -/
theorem ContinuousAddEquiv.exists_lpEquiv_of_isAddHaarMeasure
    {X Y : Type*} [AddGroup X] [AddGroup Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [LocallyCompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : X ≃ₜ+ Y) (μ : Measure X) (ν : Measure Y) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E] :
    ∃ A : Lp E p ν ≃ₗᵢ[𝕜] Lp E p μ, ∀ f, A f =ᵐ[μ] fun x ↦
      (Measure.addHaarScalarFactor (ν.map d.symm) μ : ℝ) ^ p.toReal⁻¹ • f (d x) := by
  have : (ν.map d.symm).IsAddHaarMeasure := d.symm.isAddHaarMeasure_map ν
  let c := Measure.addHaarScalarFactor (ν.map d.symm) μ
  have hc : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hg : MeasurePreserving d.symm ν (c • μ) :=
    ⟨d.symm.continuous.measurable, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hf : MeasurePreserving d (c • μ) ν := by
    refine ⟨d.continuous.measurable, ?_⟩
    rw [← hg.map_eq, Measure.map_map (g := d) (f := d.symm) d.continuous.measurable
      d.symm.continuous.measurable,
      Function.comp_def]
    simp
  let T : Lp E p ν ≃ₗᵢ[𝕜] Lp E p (c • μ) :=
    Lp.compMeasurePreservingₗᵢEquiv 𝕜 hf hg (.of_forall d.apply_symm_apply)
  refine ⟨T.trans (Lp.smulMeasureₗᵢ μ p 𝕜 hc), fun f ↦ ?_⟩
  have hT : ⇑(T f) =ᵐ[μ] f ∘ d := (Measure.ae_smul_measure_iff hc).mp
    (Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 hf hg (.of_forall d.apply_symm_apply) f)
  filter_upwards [Lp.coeFn_smulMeasureₗᵢ (𝕜 := 𝕜) hc (T f), hT] with x hx h
  rw [LinearIsometryEquiv.trans_apply, hx, h, Function.comp_apply]
