/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Mass
import TauCeti.Probability.Kernel.Composition.Stationary
import TauCeti.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Relative products of an invariant measure

Draw a point from the invariant probability. Then draw a second point
conditionally on the first label. If the dynamics preserve equality
of labels in both directions, the law of this pair is invariant.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableEq Y] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X ≃ᵐ X} {a : X → Y}

/-- Conditional laws of an invariant partition commute with the dynamics. -/
theorem _root_.MeasureTheory.MeasurePreserving.conditionalMeasure_equivariant
    (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hi : ∀ x y, a (T y) = a (T x) ↔ a y = a x) :
    ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map T = conditionalMeasure μ a (T x) := by
  let κ := (factorDisintegration a μ).comap a ha
  let ρ := (κ.comap T.symm T.symm.measurable).map T
  have hκ : μ.bind κ = μ := by
    have heq := Measurable.bind_conditionalMeasure (μ := μ) ha
    rw [funext (conditionalMeasure_def μ a)] at heq
    exact heq
  have hr (x : X) : ρ x = (κ (T.symm x)).map T :=
    Kernel.map_apply _ T.measurable _
  have hρ : μ.bind ρ = μ := by
    have hinv := Kernel.Invariant.map_of_map_apply (κ := κ) (η := ρ) (μ := μ) T.measurable
      (fun x ↦ by rw [hr, T.symm_apply_apply]) hκ
    rw [hT.map_eq] at hinv
    exact hinv
  have hmem : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, a y = a x := by
    have h := ae_ae_conditionalMeasure_eq ha μ
    simp_rw [conditionalMeasure_def] at h
    exact h
  have he : κ =ᵐ[μ] ρ := by
    apply ae_eq_of_stationary_kernels hκ hρ
    · filter_upwards [(MeasurePreserving.symm T hT).quasiMeasurePreserving.ae hmem] with x hx
      rw [hr]
      rw [T.measurableEmbedding.ae_map_iff]
      filter_upwards [hx] with y hy
      apply congrArg (factorDisintegration a μ)
      simpa only [T.apply_symm_apply] using (hi (T.symm x) y).mpr hy
    · filter_upwards [hmem] with x hx
      filter_upwards [hx] with y hy
      rw [hr, hr]
      apply congrArg (Measure.map T)
      apply congrArg (factorDisintegration a μ)
      apply (hi _ _).mp
      simpa only [T.apply_symm_apply] using hy
    · filter_upwards [hmem] with x hx
      filter_upwards [hx] with y hy using congrArg (factorDisintegration a μ) hy
  filter_upwards [hT.quasiMeasurePreserving.ae he] with x hx
  rw [hr, T.symm_apply_apply] at hx
  rw [conditionalMeasure_def, conditionalMeasure_def]
  exact hx.symm

/-- The relative product over an invariant partition is invariant. -/
theorem _root_.MeasureTheory.MeasurePreserving.measurePreserving_relativeProduct
    (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hi : ∀ x y, a (T y) = a (T x) ↔ a y = a x) :
    let π := μ ⊗ₘ (factorDisintegration a μ).comap a ha
    MeasurePreserving (Prod.map T T) π π := by
  let κ := (factorDisintegration a μ).comap a ha
  have hm : Measurable (Prod.map T T) := T.measurable.prodMap T.measurable
  refine ⟨hm, ?_⟩
  have he : κ.map T =ᵐ[μ] κ.comap T T.measurable := by
    filter_upwards [MeasurePreserving.conditionalMeasure_equivariant hT ha hi] with x hx
    rw [conditionalMeasure_def, conditionalMeasure_def] at hx
    rw [Kernel.map_apply _ T.measurable]
    exact hx
  have hf : Prod.map T T = (Prod.map T id) ∘ (Prod.map id T) := rfl
  rw [hf, ← Measure.map_map (T.measurable.prodMap measurable_id)
    (measurable_id.prodMap T.measurable), ← Measure.compProd_map T.measurable,
    Measure.compProd_congr he, Measure.map_prodMap_compProd_comap, hT.map_eq]

end TauCeti
