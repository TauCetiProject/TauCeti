/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Uniqueness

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
theorem conditionalMeasure_equivariant (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hi : ∀ x y, a (T y) = a (T x) ↔ a y = a x) :
    ∀ᵐ x ∂μ, (conditionalMeasure μ a x).map T = conditionalMeasure μ a (T x) := by
  let κ := (factorDisintegration a μ).comap a ha
  let ρ := (κ.comap T.symm T.symm.measurable).map T
  have hκ : μ.bind κ = μ := by
    ext s hs
    rw [Measure.bind_apply hs κ.measurable.aemeasurable]
    have h := lintegral_conditionalMeasure (μ := μ) ha (measurable_one.indicator hs)
    simp_rw [lintegral_indicator_one hs, conditionalMeasure_def] at h
    exact h
  have hr (x : X) : ρ x = (κ (T.symm x)).map T :=
    Kernel.map_apply _ T.measurable _
  have hρ : μ.bind ρ = μ := by
    ext s hs
    rw [Measure.bind_apply hs ρ.measurable.aemeasurable]
    simp_rw [hr, T.map_apply]
    rw [(MeasurePreserving.symm T hT).lintegral_comp (κ.measurable_coe (T.measurable hs)),
      ← Measure.bind_apply (T.measurable hs) κ.measurable.aemeasurable, hκ,
      ← T.map_apply, hT.map_eq]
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
theorem measurePreserving_relativeProduct (hT : MeasurePreserving T μ μ) (ha : Measurable a)
    (hi : ∀ x y, a (T y) = a (T x) ↔ a y = a x) :
    let π := μ ⊗ₘ (factorDisintegration a μ).comap a ha
    MeasurePreserving (Prod.map T T) π π := by
  let κ := (factorDisintegration a μ).comap a ha
  have hm : Measurable (Prod.map T T) := T.measurable.prodMap T.measurable
  refine ⟨hm, Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
  rw [Measure.map_apply hm (hs.prod ht), preimage_prod_map_prod,
    Measure.compProd_apply_prod (T.measurable hs) (T.measurable ht),
    Measure.compProd_apply_prod hs ht, ← lintegral_indicator (T.measurable hs),
    ← lintegral_indicator hs, ← hT.lintegral_comp ((κ.measurable_coe ht).indicator hs)]
  apply lintegral_congr_ae
  filter_upwards [conditionalMeasure_equivariant hT ha hi] with x hx
  rw [conditionalMeasure_def, conditionalMeasure_def] at hx
  have he : κ x (T ⁻¹' t) = κ (T x) t := by rw [← T.map_apply]; exact congrArg (· t) hx
  dsimp only [κ] at he
  by_cases hsx : T x ∈ s
  · rw [indicator_of_mem (mem_preimage.mpr hsx), indicator_of_mem hsx, he]
  · rw [indicator_of_notMem (mt mem_preimage.mp hsx), indicator_of_notMem hsx]

end TauCeti
