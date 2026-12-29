/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Hausdorff.Energy

/-!
# Hausdorff dimension of images under random maps

Let `G : T → Ω → X` be a jointly measurable family of random maps `t ↦ G t ω` into an extended
metric space, and let `P` be a measure on `Ω`. The mean of the `α`-energy of the image of a measure
`μ` on `T` is the double integral over `μ` of the mean kernel
`∫⁻ ω, edist (G t ω) (G s ω) ^ (-α) ∂P`. If this mean kernel is at most a constant times
`edist t s ^ (-β)`, then the mean `α`-energy is at most this constant times the `β`-energy of `μ`,
and the image of a set of nonzero `β`-capacity almost surely has Hausdorff dimension at least `α`.
This is the energy method for lower bounds on the dimension of random sets.

## Main results

* `TauCeti.lintegral_energy_map`: the mean energy of a random image measure as a double integral of
  the mean kernel.
* `TauCeti.lintegral_energy_map_le`: the bound of the mean `α`-energy of the image by the
  `β`-energy.
* `TauCeti.ae_le_dimH_image_of_lintegral_energy_map_ne_top`: if the image of `μ` has finite mean
  `α`-energy and `μ A ≠ 0`, then almost surely the image of `A` has dimension at least `α`.
* `TauCeti.ae_le_dimH_image_of_capacity_ne_zero`: the dimension bound for the image of a set of
  nonzero `β`-capacity.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  the proofs of Theorems 6.4.3 and 7.1.2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {T Ω X : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace X]
  {G : T → Ω → X}

section PseudoEMetricSpace

variable [PseudoEMetricSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

section MeasurableSpace

variable [MeasurableSpace T]

/-- The potential of the image of a measure under a jointly measurable random map, at the image of
a point `t`, is jointly measurable in chance and `t`. -/
theorem measurable_lintegral_edist_rpow (hG : Measurable (Function.uncurry G)) (μ : Measure T)
    [SFinite μ] (q : ℝ) :
    Measurable fun p : Ω × T ↦ ∫⁻ s, edist (G p.2 p.1) (G s p.1) ^ q ∂μ :=
  Measurable.lintegral_prod_right' (((hG.comp (measurable_fst.snd.prodMk measurable_fst.fst)).edist
    (hG.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const _)

/-- The energy of the image of a measure under a jointly measurable random map is measurable. -/
theorem measurable_energy_map (hG : Measurable (Function.uncurry G)) (μ : Measure T) [SFinite μ]
    (α : ℝ) : Measurable fun ω ↦ energy α (μ.map (G · ω)) := by
  have hGω (ω : Ω) : Measurable (G · ω) := hG.comp (measurable_id.prodMk measurable_const)
  simp_rw [energy_map (hGω _)]
  exact (measurable_lintegral_edist_rpow hG μ _).lintegral_prod_right'

/-- **Mean energy of a random image measure.** For a jointly measurable random map `G`, the mean of
the `α`-energy of the image of `μ` is the double integral of the mean of the Riesz kernel. -/
theorem lintegral_energy_map [SFinite P] (hG : Measurable (Function.uncurry G)) (μ : Measure T)
    [SFinite μ] (α : ℝ) :
    ∫⁻ ω, energy α (μ.map (G · ω)) ∂P =
      ∫⁻ t, ∫⁻ s, ∫⁻ ω, edist (G t ω) (G s ω) ^ (-α) ∂P ∂μ ∂μ := by
  have hGω (ω : Ω) : Measurable (G · ω) := hG.comp (measurable_id.prodMk measurable_const)
  simp_rw [energy_map (hGω _)]
  rw [lintegral_lintegral_swap (measurable_lintegral_edist_rpow hG μ _).aemeasurable]
  exact lintegral_congr fun t ↦ lintegral_lintegral_swap
    (((hG.comp (measurable_const.prodMk measurable_fst)).edist
      (hG.comp (measurable_snd.prodMk measurable_fst))).pow_const _).aemeasurable

end MeasurableSpace

/-- If the mean of the kernel `edist · · ^ (-α)` between the random images of `t` and `s` is at most
`C * edist t s ^ (-β)`, then the image of `μ` has mean `α`-energy at most `C * energy β μ`. -/
theorem lintegral_energy_map_le [PseudoEMetricSpace T] [MeasurableSpace T] [SFinite P]
    (hG : Measurable (Function.uncurry G)) {α β : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ t s, ∫⁻ ω, edist (G t ω) (G s ω) ^ (-α) ∂P ≤ C * edist t s ^ (-β)) (μ : Measure T)
    [SFinite μ] : ∫⁻ ω, energy α (μ.map (G · ω)) ∂P ≤ C * energy β μ :=
  calc ∫⁻ ω, energy α (μ.map (G · ω)) ∂P
      ≤ ∫⁻ t, ∫⁻ s, C * edist t s ^ (-β) ∂μ ∂μ :=
        (lintegral_energy_map hG μ α).trans_le
          (lintegral_mono fun t ↦ lintegral_mono fun s ↦ h t s)
    _ = C * energy β μ := by simp_rw [lintegral_const_mul' _ _ hC, energy_def]

end PseudoEMetricSpace

section EMetricSpace

variable [EMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- If the image of `μ` under a jointly measurable random map has finite mean `α`-energy and
`μ A ≠ 0`, then almost surely the image of `A` has Hausdorff dimension at least `α`. The set `A`
need not be measurable, and the null set depends on `A`. -/
theorem ae_le_dimH_image_of_lintegral_energy_map_ne_top [MeasurableSpace T]
    (hG : Measurable (Function.uncurry G)) {μ : Measure T} [SFinite μ] {A : Set T} (hA : μ A ≠ 0)
    {α : ℝ} (h : ∫⁻ ω, energy α (μ.map (G · ω)) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ENNReal.ofReal α ≤ dimH ((G · ω) '' A) := by
  rcases le_or_gt α 0 with hα | hα
  · exact .of_forall fun _ ↦ by simp [ENNReal.ofReal_of_nonpos hα]
  filter_upwards [ae_lt_top (measurable_energy_map hG μ α) h] with ω hω
  have hGω : Measurable (G · ω) := hG.comp (measurable_id.prodMk measurable_const)
  refine le_dimH_of_energy_ne_top (μ := μ.map (G · ω)) (fun h0 ↦ hA ?_) hα
    (energy_def α (μ.map (G · ω)) ▸ hω.ne)
  exact measure_mono_null (subset_preimage_image _ _)
    (nonpos_iff_eq_zero.1 (h0 ▸ Measure.le_map_apply hGω.aemeasurable _))

/-- **The energy method for random images.** Let `G` be a jointly measurable random map for which
the mean of the kernel `edist · · ^ (-α)` between the images of `t` and `s` is at most
`C * edist t s ^ (-β)`. If `A` has nonzero `β`-capacity, then almost surely the image of `A` has
Hausdorff dimension at least `α`. The set `A` need not be measurable, and the null set depends on
`A`. -/
theorem ae_le_dimH_image_of_capacity_ne_zero [PseudoEMetricSpace T] [MeasurableSpace T] [SFinite P]
    (hG : Measurable (Function.uncurry G)) {α β : ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ t s, ∫⁻ ω, edist (G t ω) (G s ω) ^ (-α) ∂P ≤ C * edist t s ^ (-β)) {A : Set T}
    (hA : capacity β A ≠ 0) : ∀ᵐ ω ∂P, ENNReal.ofReal α ≤ dimH ((G · ω) '' A) := by
  obtain ⟨μ, hμ, hμA, hμE⟩ := capacity_ne_zero_iff.1 hA
  -- `μ` is a probability measure giving `Aᶜ` measure zero, so it charges `A`
  have hA0 : μ A ≠ 0 := fun h0 ↦ by simpa [h0, hμA] using measure_univ_le_add_compl (μ := μ) A
  exact ae_le_dimH_image_of_lintegral_energy_map_ne_top hG hA0
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hμE.ne) (lintegral_energy_map_le hG hC h μ))

end EMetricSpace

end TauCeti
