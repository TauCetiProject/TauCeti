/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic

/-!
# Scaling the measure along orbits

Multiplying the measure on the acting group by a positive finite scalar multiplies an
orbit cutoff by its inverse. Consequently the law of an invariant observable on the
quotient scales inversely with the group measure. This gives the dependence of orbital
integrals on the normalization of centralizer Haar measure.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

/-- Rescaling an orbit cutoff inversely to the acting measure preserves its normalization. -/
@[to_additive IsAddOrbitCutoff.inv_smul /-- Rescaling an additive orbit cutoff inversely to the
acting measure preserves its normalization. -/]
theorem IsOrbitCutoff.inv_smul [SMul H X] {ν : Measure H} {β : X → ℝ≥0∞}
    (hβ : IsOrbitCutoff ν β) (c : ℝ≥0∞ˣ) :
    IsOrbitCutoff ((c : ℝ≥0∞) • ν) ((↑c⁻¹ : ℝ≥0∞) • β) := by
  refine ⟨hβ.measurable.const_smul _, fun x ↦ ?_⟩
  simp only [lintegral_smul_measure, Pi.smul_apply, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.isUnit_iff.mp c⁻¹.isUnit).2, hβ.lintegral_smul]
  simp

/-- The pushforward of the cutoff measure by an invariant observable scales inversely
with the measure on the acting group. Taking the observable to be the orbit projection
gives the formula for the quotient measure itself. -/
theorem Measure.map_smul_cutoffMeasure [Group H] [MulAction H X] [MeasurableInv H]
    [MeasurableSMul₂ H X] (ν : Measure H) [SFinite ν] [ν.IsInvInvariant] [HasOrbitCutoff ν X]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ] (c : ℝ≥0∞ˣ)
    {Y : Type*} [MeasurableSpace Y] {F : X → Y} (hF : Measurable F)
    (hinv : ∀ (h : H) (x : X), F (h • x) = F x) :
    (((c : ℝ≥0∞) • ν).cutoffMeasure μ).map F = (↑c⁻¹ : ℝ≥0∞) • (ν.cutoffMeasure μ).map F := by
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := X)
  have : ((c : ℝ≥0∞) • ν).IsInvInvariant := ⟨by
    rw [Measure.inv, Measure.map_smul _ measurable_inv.aemeasurable,
      ← Measure.inv, Measure.inv_eq_self]⟩
  rw [((hβ.inv_smul c).identDistrib_cutoffMeasure (μ := μ) hF hinv).map_eq,
    withDensity_smul _ hβ.measurable, Measure.map_smul _ hF.aemeasurable, Measure.cutoffMeasure_def]

/-- The ambient pushforward of an invariant observable is its quotient pushforward multiplied
by the total mass of the acting group. Even for infinite group measure, the formula identifies
the null sets of the two pushforwards. -/
theorem Measure.map_eq_smul_map_cutoffMeasure [Group H] [MulAction H X] [MeasurableInv H]
    [MeasurableSMul₂ H X] (ν : Measure H) [SFinite ν] [ν.IsInvInvariant] [HasOrbitCutoff ν X]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure H X μ]
    {Y : Type*} [MeasurableSpace Y] {F : X → Y} (hF : Measurable F)
    (hinv : ∀ (h : H) (x : X), F (h • x) = F x) :
    μ.map F = ν Set.univ • (ν.cutoffMeasure μ).map F := by
  have hπ := measurePreserving_cutoffMeasure (ν := ν) (μ := μ)
  calc
    μ.map F = ((ν.cutoffMeasure μ).prod ν).map (fun p : X × H ↦ F (p.2 • p.1)) := by
      conv_lhs => rw [← hπ.map_eq, Measure.map_map hF hπ.measurable]
      rfl
    _ = ((ν.cutoffMeasure μ).prod ν).map (F ∘ Prod.fst) := by simp only [hinv, Function.comp_def]
    _ = _ := by
      rw [← Measure.map_map hF measurable_fst, Measure.map_fst_prod,
        Measure.map_smul _ hF.aemeasurable]

end MeasureTheory
