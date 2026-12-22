/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.FiberCardinality
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Hausdorff measure counted with multiplicity

When a continuous map out of a locally compact second-countable Kolmogorov space is postcomposed
with a Lipschitz map, its integrated fiber cardinality increases by at most the
Lipschitz constant raised to the Hausdorff dimension. The estimate uses Euclidean-normalized
Hausdorff measure and applies to extended metric targets.

A bi-Lipschitz coordinate change on the target compares the Hausdorff integrals of weighted fiber
sums in both directions (`MeasureTheory.tsum_fiber_comparison_of_comp_eqOn`).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace LipschitzWith

/-- A Lipschitz map increases the (d)-dimensional volume counted with multiplicity
by at most its Lipschitz constant to the power (d). -/
theorem lintegral_toENNReal_encard_fiber_comp_le {X Y Z : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T0Space X] [SecondCountableTopology X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {K : ℝ≥0} {g : Y → Z} (hg : LipschitzWith K g)
    {f : X → Y} (hf : Continuous f) (d : ℕ) :
    (∫⁻ z, (((g ∘ f) ⁻¹' {z}).encard : ℝ≥0∞) ∂μHE[d]) ≤
      (K : ℝ≥0∞) ^ d * (∫⁻ y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[d]) :=
  hf.lintegral_toENNReal_encard_fiber_comp_le hg.continuous _ _ _
    (fun _ _ ↦ hg.lipschitzOnWith.euclideanHausdorffMeasure_image_le d)

end LipschitzWith

namespace MeasureTheory

/-- A bi-Lipschitz coordinate change transfers almost-everywhere measurability of weighted fiber
sums and compares their Hausdorff integrals by the common Lipschitz constant to the given
degree. -/
theorem tsum_fiber_comparison_of_comp_eqOn {X Y Z : Type*} [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : X → Y} {g : X → Z} {j : Y → Z} {i : Z → Y} {s : Set X} {U : Set Y} {w : X → ℝ≥0∞}
    {r : ℝ≥0} {d : ℕ} (hU : NullMeasurableSet U μHE[d])
    (hj : LipschitzOnWith r j U) (hi : LipschitzOnWith r i (j '' U))
    (hij : LeftInvOn i j U) (hfs : MapsTo f s U) (hg : EqOn g (j ∘ f) s)
    (hameas : AEMeasurable (fun z ↦ ∑' x : ↥(s ∩ g ⁻¹' {z}), w x) μHE[d]) :
    AEMeasurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) μHE[d] ∧
    (∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂μHE[d]) ≤
      (r : ℝ≥0∞) ^ d * (∫⁻ z, ∑' x : ↥(s ∩ g ⁻¹' {z}), w x ∂μHE[d]) ∧
    (∫⁻ z, ∑' x : ↥(s ∩ g ⁻¹' {z}), w x ∂μHE[d]) ≤
      (r : ℝ≥0∞) ^ d * (∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂μHE[d]) := by
  let μ : Measure Y := μHE[d].restrict U
  let ν : Measure Z := μHE[d].restrict (j '' U)
  let k : ℝ≥0∞ := (r : ℝ≥0∞) ^ d
  let N : Y → ℝ≥0∞ := fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x
  let G : Z → ℝ≥0∞ := fun z ↦ ∑' x : ↥(s ∩ g ⁻¹' {z}), w x
  have hμ : μ.map j ≤ k • ν :=
    hi.map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn hij hj.continuousOn d hU
  have hν : ν ≤ k • μ.map j := hj.restrict_euclideanHausdorffMeasure_image_le_smul_map d hU
  have ha : AEMeasurable G (μ.map j) :=
    hameas.mono_ac ((Measure.absolutelyContinuous_of_le hμ).trans
      (Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous))
  have hcomp (y : Y) (hy : y ∈ U) : G (j y) = N y := by
    have hset : s ∩ g ⁻¹' {j y} = s ∩ f ⁻¹' {y} := by
      ext x
      refine and_congr_right fun hx ↦ ?_
      simp only [mem_preimage, mem_singleton_iff, hg hx, Function.comp_apply]
      exact hij.injOn.eq_iff (hfs hx) hy
    simp only [G, N]
    rw [hset]
  have hae : G ∘ j =ᵐ[μ] N := (ae_restrict_mem₀ hU).mono hcomp
  have hmapmeas : AEMeasurable j μ := hj.continuousOn.aemeasurable₀ hU
  have hsupport : Function.support N ⊆ U :=
    (support_tsum_fiber_subset_image f s w).trans hfs.image_subset
  have hgSupport : Function.support G ⊆ j '' U :=
    (support_tsum_fiber_subset_image g s w).trans (by
      rw [hg.image_eq, image_comp]
      exact image_mono hfs.image_subset)
  have hameas' : AEMeasurable N μHE[d] := by
    have hp := (aemeasurable_indicator_iff₀ hU).mpr ((ha.comp_aemeasurable hmapmeas).congr hae)
    rwa [indicator_eq_self.2 hsupport] at hp
  have hIntegral : (∫⁻ y, N y ∂μ) = ∫⁻ z, G z ∂μ.map j := by
    rw [lintegral_map' ha hmapmeas]
    exact lintegral_congr_ae hae.symm
  refine ⟨hameas', ?_, ?_⟩ <;>
    rw [← setLIntegral_eq_of_support_subset hsupport,
      ← setLIntegral_eq_of_support_subset hgSupport, hIntegral]
  · simpa only [lintegral_smul_measure, smul_eq_mul] using lintegral_mono' (f := G) hμ le_rfl
  · simpa only [lintegral_smul_measure, smul_eq_mul] using lintegral_mono' (f := G) hν le_rfl

end MeasureTheory
