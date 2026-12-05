/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Measure
public import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Topology.Algebra.Support

/-!
# Local mass convergence against continuous tests

For real-linear functionals on vector-valued test functions, locally uniform mass bounds and
regional mass convergence give convergence of integrals against their mass measures for every
continuous real function with compact support in `U ∩ Ω`. The mass bounds are eventual along
a countably generated filter; regional convergence is required only on open sets whose closures
lie in `U ∩ Ω` and whose frontiers have zero limit mass. The layer-cake formula uses convergence
at almost every superlevel set: only countably many levels can carry positive limit mass.

This is a local version of the portmanteau criterion for continuity sets, analogous to
condition (B) in Mathlib's `MeasureTheory.Measure.Portmanteau`. The proof follows the
continuity-set-to-integral implication of Billingsley's portmanteau theorem, using layer cake
and dominated convergence with a local mass bound.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Theorem 2.1
  (the portmanteau theorem for probability measures; here adapted to locally finite mass measures).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set TestFunction Topology TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {n : ℕ∞} {𝓕 : Type*} [FunLike 𝓕 𝓓^{n}(Ω, F) ℝ]
  [LinearMapClass 𝓕 ℝ 𝓓^{n}(Ω, F) ℝ] {ι : Type*} {l : Filter ι}

private theorem integrable_comp_subtypeVal_massMeasure (S : 𝓕) {g : E → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ (Ω : Set E)) :
    Integrable (fun x : Ω ↦ g x) (massMeasure S) :=
  (hg.comp continuous_subtypeVal).integrable_of_hasCompactSupport (hgc.comp_subtypeVal hgs)

private theorem ae_tendsto_massMeasure_superlevel {T : 𝓕} {Tn : ι → 𝓕}
    (hT : HasLocallyFiniteMass T) (hTn : ∀ n, HasLocallyFiniteMass (Tn n)) {U : Set E}
    (hmass : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      massMeasure T ((Subtype.val : Ω → E) ⁻¹' frontier W) = 0 →
      Tendsto (fun n ↦ localMass (Tn n) W) l (𝓝 (localMass T W)))
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U ∩ (Ω : Set E)) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n ↦ (massMeasure (Tn n)).real {x : Ω | t < f x}) l
        (𝓝 ((massMeasure T).real {x : Ω | t < f x})) := by
  have hlevels := (Measure.countable_meas_level_set_pos (μ := massMeasure T)
    (hf.comp continuous_subtypeVal).measurable).ae_notMem (volume.restrict (Ioi 0))
  filter_upwards [hlevels, ae_restrict_mem measurableSet_Ioi] with t ht htpos
  have hAo : IsOpen {x | t < f x} := isOpen_lt continuous_const hf
  have hA : closure {x | t < f x} ⊆ tsupport f :=
    closure_minimal (TauCeti.setOf_lt_subset_tsupport htpos) isClosed_closure
  have hnull : massMeasure T ((Subtype.val : Ω → E) ⁻¹' frontier {x | t < f x}) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (nonpos_iff_eq_zero.1 (not_lt.1 ht))
    exact ((frontier_lt_subset_eq continuous_const hf) hx).symm
  have hfinite : localMass T {x | t < f x} ≠ ∞ :=
    ne_top_of_le_ne_top
      ((hasLocallyFiniteMass_iff_localMass_ne_top _).1 hT _ hfc
        (hfs.trans inter_subset_right))
      (localMass_mono (subset_closure.trans hA))
  -- Superlevels on the subtype are preimages of the ambient superlevels.
  have hpre : {x : Ω | t < f x} = (Subtype.val : Ω → E) ⁻¹' {x | t < f x} := rfl
  simp only [measureReal_def, hpre, massMeasure_preimage_coe hT hAo,
    fun i ↦ massMeasure_preimage_coe (hTn i) hAo]
  exact (ENNReal.tendsto_toReal hfinite).comp
    (hmass {x | t < f x} hAo (hfc.of_isClosed_subset isClosed_closure hA) (hA.trans hfs) hnull)

private theorem tendsto_integral_massMeasure_of_nonneg [l.IsCountablyGenerated] {T : 𝓕} {Tn : ι → 𝓕}
    (hT : HasLocallyFiniteMass T) (hTn : ∀ n, HasLocallyFiniteMass (Tn n)) {U : Set E}
    (hbound : ∀ K : Set E, IsCompact K → K ⊆ U ∩ (Ω : Set E) →
      ∃ C : ℝ≥0, ∀ᶠ i in l, localMass (Tn i) K ≤ C)
    (hmass : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      massMeasure T ((Subtype.val : Ω → E) ⁻¹' frontier W) = 0 →
      Tendsto (fun n ↦ localMass (Tn n) W) l (𝓝 (localMass T W)))
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U ∩ (Ω : Set E)) (hnn : ∀ x, 0 ≤ f x) :
    Tendsto (fun n ↦ ∫ x : Ω, f x ∂massMeasure (Tn n)) l
      (𝓝 (∫ x : Ω, f x ∂massMeasure T)) := by
  obtain ⟨C, hC⟩ := hbound (tsupport f) hfc hfs
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hlayer (S : 𝓕) :
      (∫ x : Ω, f x ∂massMeasure S) =
        ∫ t in Ioc 0 M, (massMeasure S).real ((Subtype.val : Ω → E) ⁻¹' {x | t < f x}) := by
    have hi := integrable_comp_subtypeVal_massMeasure S hf hfc (hfs.trans inter_subset_right)
    rw [hi.integral_eq_integral_Ioc_meas_le
      (.of_forall fun x ↦ hnn x) (.of_forall fun x ↦ (le_abs_self (f x)).trans (hM x))]
    apply integral_congr_ae
    filter_upwards [meas_le_ae_eq_meas_lt (massMeasure S) (volume.restrict (Ioc 0 M))
      (fun x : Ω ↦ f x)] with t ht
    exact congrArg ENNReal.toReal ht
  simp only [hlayer]
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 M))
    (fun _ ↦ (C : ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun i ↦ by
      have hmono : Antitone
          (fun t ↦ massMeasure (Tn i) ((Subtype.val : Ω → E) ⁻¹' {x | t < f x})) :=
        fun _ _ h ↦ measure_mono fun _ hx ↦ h.trans_lt hx
      exact (ENNReal.measurable_toReal.comp hmono.measurable).aestronglyMeasurable
  · filter_upwards [hC] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hA : {x : E | t < f x} ⊆ tsupport f :=
      TauCeti.setOf_lt_subset_tsupport ht.1
    have hb : massMeasure (Tn i) ((Subtype.val : Ω → E) ⁻¹' {x | t < f x}) ≤
        (C : ℝ≥0∞) := by
      rw [massMeasure_preimage_coe (hTn i) (isOpen_lt continuous_const hf)]
      exact (localMass_mono hA).trans hi
    simpa only [measureReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hb
  · exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
      (ae_tendsto_massMeasure_superlevel hT hTn hmass hf hfc hfs)

/-- The mass measures converge against every continuous real function with compact support in
`U ∩ Ω`, provided the local masses are eventually uniformly bounded on compact subsets of
`U ∩ Ω` and converge on open regions whose closures are compact and contained in `U ∩ Ω`
and whose frontiers have zero limit mass. -/
theorem tendsto_integral_massMeasure_of_tendsto_localMass [l.IsCountablyGenerated]
    {T : 𝓕} {Tn : ι → 𝓕}
    (hT : HasLocallyFiniteMass T) (hTn : ∀ n, HasLocallyFiniteMass (Tn n)) {U : Set E}
    (hbound : ∀ K : Set E, IsCompact K → K ⊆ U ∩ (Ω : Set E) →
      ∃ C : ℝ≥0, ∀ᶠ i in l, localMass (Tn i) K ≤ C)
    (hmass : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      massMeasure T ((Subtype.val : Ω → E) ⁻¹' frontier W) = 0 →
      Tendsto (fun n ↦ localMass (Tn n) W) l (𝓝 (localMass T W)))
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U ∩ (Ω : Set E)) :
    Tendsto (fun n ↦ ∫ x : Ω, f x ∂massMeasure (Tn n)) l
      (𝓝 (∫ x : Ω, f x ∂massMeasure T)) := by
  have hpos : tsupport (fun x ↦ max (f x) 0) ⊆ tsupport f :=
    tsupport_comp_subset (g := fun y : ℝ ↦ max y 0) (max_self 0) f
  have hneg : tsupport (fun x ↦ max (-f x) 0) ⊆ tsupport f :=
    tsupport_comp_subset (g := fun y : ℝ ↦ max (-y) 0) (by simp) f
  have hcpos := hfc.of_isClosed_subset isClosed_closure hpos
  have hcneg := hfc.of_isClosed_subset isClosed_closure hneg
  have hcontpos : Continuous (fun x ↦ max (f x) 0) := hf.max continuous_const
  have hcontneg : Continuous (fun x ↦ max (-f x) 0) := hf.neg.max continuous_const
  have htpos := tendsto_integral_massMeasure_of_nonneg hT hTn hbound hmass hcontpos hcpos
    (hpos.trans hfs) (fun x ↦ le_max_right _ _)
  have htneg := tendsto_integral_massMeasure_of_nonneg hT hTn hbound hmass hcontneg hcneg
    (hneg.trans hfs) (fun x ↦ le_max_right _ _)
  have heq (S : 𝓕) :
      (∫ x : Ω, f x ∂massMeasure S) =
        (∫ x : Ω, max (f x) 0 ∂massMeasure S) -
          ∫ x : Ω, max (-f x) 0 ∂massMeasure S := by
    rw [← integral_sub
      (integrable_comp_subtypeVal_massMeasure S hcontpos hcpos
        (hpos.trans (hfs.trans inter_subset_right)))
      (integrable_comp_subtypeVal_massMeasure S hcontneg hcneg
        (hneg.trans (hfs.trans inter_subset_right)))]
    congr 1
    ext x
    exact (max_zero_sub_max_neg_zero_eq_self (f x)).symm
  simpa only [heq] using htpos.sub htneg

end Distribution
