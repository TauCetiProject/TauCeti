/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.LocalMinimization
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Local mass convergence against continuous tests

With locally uniform mass bounds, regional mass convergence on open sets whose frontiers
have zero limit mass gives convergence against compactly supported continuous tests. The
layer-cake formula uses convergence at almost every superlevel set: only countably many
levels can carry positive limit mass. This is an analytic prerequisite for the minimizing-limit
comparison, independent of the geometric construction of integral splicings and fillings.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set TestFunction Topology TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k : ℕ}

local notation "𝒞[" k "]" => 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ

private theorem hasCompactSupport_comp_coe {X : Type*} [TopologicalSpace X] {W : Opens X}
    {f : X → ℝ} (hf : HasCompactSupport f) (hs : tsupport f ⊆ (W : Set X)) :
    HasCompactSupport (fun x : W ↦ f x) := by
  have hi : IsInducing (Subtype.val : W → X) := IsEmbedding.subtypeVal.isInducing
  have hK : IsCompact ((Subtype.val : W → X) ⁻¹' tsupport f) :=
    hi.isCompact_preimage' hf (by simpa using hs)
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ ?_)
  · exact fun _ hx ↦ subset_tsupport _ hx
  · exact isClosed_closure.preimage continuous_subtypeVal

private theorem integral_eq_setIntegral_meas_lt_of_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : ∀ x, f x ≤ M) :
    (∫ x, f x ∂μ) = ∫ t in Ioc 0 M, μ.real {x | t < f x} := by
  rw [hf.integral_eq_integral_meas_lt (Eventually.of_forall hf₀)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  intro t ht
  have hMt : M < t := lt_of_not_ge fun h ↦ ht.2 ⟨ht.1, h⟩
  have he : {x | t < f x} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx ↦
    (not_lt_of_ge (hM x)).elim (hMt.trans hx)
  rw [he, measureReal_empty]

omit [FiniteDimensional ℝ E] in
private theorem ae_tendsto_massMeasure_superlevel {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]}
    (hT : HasLocallyFiniteMass T) (hTn : ∀ n, HasLocallyFiniteMass (Tn n)) {U : Set E}
    (hmass : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      massMeasure T ((Subtype.val : Ω → E) ⁻¹' frontier W) = 0 →
      Tendsto (fun n ↦ localMass (Tn n) W) atTop (𝓝 (localMass T W)))
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U ∩ (Ω : Set E)) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n ↦ (massMeasure (Tn n)).real {x : Ω | t < f x}) atTop
        (𝓝 ((massMeasure T).real {x : Ω | t < f x})) := by
  have hlevels := (Measure.countable_meas_level_set_pos (μ := massMeasure T)
    (hf.comp continuous_subtypeVal).measurable).ae_notMem (volume.restrict (Ioi 0))
  filter_upwards [hlevels, ae_restrict_mem measurableSet_Ioi] with t ht htpos
  let A : Set E := {x | t < f x}
  have hAo : IsOpen A := isOpen_lt continuous_const hf
  have hA : closure A ⊆ tsupport f :=
    closure_minimal (fun x hx ↦ subset_tsupport f (ne_of_gt (htpos.trans hx))) isClosed_closure
  have hnull : massMeasure T ((Subtype.val : Ω → E) ⁻¹' frontier A) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (nonpos_iff_eq_zero.1 (not_lt.1 ht))
    exact ((frontier_lt_subset_eq continuous_const hf) hx).symm
  have hfinite : localMass T A ≠ ∞ :=
    ne_top_of_le_ne_top
      ((hasLocallyFiniteMass_iff_localMass_ne_top _).1 hT _ hfc
        (hfs.trans inter_subset_right))
      (localMass_mono (subset_closure.trans hA))
  change Tendsto (fun n ↦
    (massMeasure (Tn n) ((Subtype.val : Ω → E) ⁻¹' A)).toReal) atTop
      (𝓝 ((massMeasure T ((Subtype.val : Ω → E) ⁻¹' A)).toReal))
  simp only [massMeasure_preimage_coe hT hAo,
    fun n ↦ massMeasure_preimage_coe (hTn n) hAo]
  exact (ENNReal.tendsto_toReal hfinite).comp
    (hmass A hAo (hfc.of_isClosed_subset isClosed_closure hA) (hA.trans hfs) hnull)

omit [FiniteDimensional ℝ E] in
private theorem tendsto_integral_massMeasure_of_nonneg {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]}
    (hT : HasLocallyFiniteMass T) (hTn : ∀ n, HasLocallyFiniteMass (Tn n)) {U : Set E}
    (hbound : ∀ K : Set E, IsCompact K → K ⊆ U ∩ (Ω : Set E) →
      ∃ C : ℝ≥0, ∀ n, localMass (Tn n) K ≤ C)
    (hmass : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      massMeasure T ((Subtype.val : Ω → E) ⁻¹' frontier W) = 0 →
      Tendsto (fun n ↦ localMass (Tn n) W) atTop (𝓝 (localMass T W)))
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U ∩ (Ω : Set E)) (hnn : ∀ x, 0 ≤ f x) :
    Tendsto (fun n ↦ ∫ x : Ω, f x ∂massMeasure (Tn n)) atTop
      (𝓝 (∫ x : Ω, f x ∂massMeasure T)) := by
  obtain ⟨C, hC⟩ := hbound (tsupport f) hfc hfs
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  let v : ℝ → Set Ω := fun t ↦ {x | t < f x}
  have hcompact := hasCompactSupport_comp_coe hfc (hfs.trans inter_subset_right)
  have hlayer (S : 𝒞[k]) :
      (∫ x : Ω, f x ∂massMeasure S) = ∫ t in Ioc 0 M, (massMeasure S).real (v t) := by
    have hc : Continuous (fun x : Ω ↦ f x) := hf.comp continuous_subtypeVal
    exact integral_eq_setIntegral_meas_lt_of_bound
      (hc.integrable_of_hasCompactSupport hcompact) (fun x ↦ hnn x)
      (fun x ↦ (le_abs_self (f x)).trans (hM x))
  simp only [hlayer]
  refine tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 M))
    (fun _ ↦ (C : ℝ)) ?_ (integrable_const _) ?_ ?_
  · intro n
    have hmono : Antitone (fun t ↦ massMeasure (Tn n) (v t)) :=
      fun _ _ h ↦ measure_mono fun _ hx ↦ h.trans_lt hx
    exact (ENNReal.measurable_toReal.comp hmono.measurable).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hA : {x : E | t < f x} ⊆ tsupport f :=
      fun x hx ↦ subset_tsupport f (ne_of_gt (ht.1.trans hx))
    have hb : massMeasure (Tn n) (v t) ≤ (C : ℝ≥0∞) := by
      rw [show v t = (Subtype.val : Ω → E) ⁻¹' {x : E | t < f x} from rfl,
        massMeasure_preimage_coe (hTn n) (isOpen_lt continuous_const hf)]
      exact (localMass_mono hA).trans (hC n)
    change ‖(massMeasure (Tn n) (v t)).toReal‖ ≤ (C : ℝ)
    simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top hb
  · exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
      (ae_tendsto_massMeasure_superlevel hT hTn hmass hf hfc hfs)

omit [FiniteDimensional ℝ E] in
/-- Locally uniform mass bounds and convergence on relatively compact open regions with
zero limit mass on their frontiers give convergence against compactly supported continuous
tests. No convergence is required on regions whose frontiers carry limit mass. -/
theorem tendsto_integral_massMeasure_of_tendsto_localMass {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]}
    (hT : HasLocallyFiniteMass T) (hTn : ∀ n, HasLocallyFiniteMass (Tn n)) {U : Set E}
    (hbound : ∀ K : Set E, IsCompact K → K ⊆ U ∩ (Ω : Set E) →
      ∃ C : ℝ≥0, ∀ n, localMass (Tn n) K ≤ C)
    (hmass : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      massMeasure T ((Subtype.val : Ω → E) ⁻¹' frontier W) = 0 →
      Tendsto (fun n ↦ localMass (Tn n) W) atTop (𝓝 (localMass T W)))
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U ∩ (Ω : Set E)) :
    Tendsto (fun n ↦ ∫ x : Ω, f x ∂massMeasure (Tn n)) atTop
      (𝓝 (∫ x : Ω, f x ∂massMeasure T)) := by
  have hpos : tsupport (fun x ↦ max (f x) 0) ⊆ tsupport f :=
    closure_mono fun x hx ↦ by
      by_contra h
      exact hx (by simp [Function.notMem_support.1 h])
  have hneg : tsupport (fun x ↦ max (-f x) 0) ⊆ tsupport f :=
    closure_mono fun x hx ↦ by
      by_contra h
      exact hx (by simp [Function.notMem_support.1 h])
  have hcpos := hfc.of_isClosed_subset isClosed_closure hpos
  have hcneg := hfc.of_isClosed_subset isClosed_closure hneg
  have hcontpos : Continuous (fun x ↦ max (f x) 0) := hf.max continuous_const
  have hcontneg : Continuous (fun x ↦ max (-f x) 0) := hf.neg.max continuous_const
  have htpos := tendsto_integral_massMeasure_of_nonneg hT hTn hbound hmass hcontpos hcpos
    (hpos.trans hfs) (fun x ↦ le_max_right _ _)
  have htneg := tendsto_integral_massMeasure_of_nonneg hT hTn hbound hmass hcontneg hcneg
    (hneg.trans hfs) (fun x ↦ le_max_right _ _)
  have heq (S : 𝒞[k]) :
      (∫ x : Ω, f x ∂massMeasure S) =
        (∫ x : Ω, max (f x) 0 ∂massMeasure S) -
          ∫ x : Ω, max (-f x) 0 ∂massMeasure S := by
    have hcp : Continuous (fun x : Ω ↦ max (f x) 0) := hcontpos.comp continuous_subtypeVal
    have hcn : Continuous (fun x : Ω ↦ max (-f x) 0) := hcontneg.comp continuous_subtypeVal
    rw [← integral_sub
      (hcp.integrable_of_hasCompactSupport
        (hasCompactSupport_comp_coe hcpos (hpos.trans (hfs.trans inter_subset_right))))
      (hcn.integrable_of_hasCompactSupport
        (hasCompactSupport_comp_coe hcneg (hneg.trans (hfs.trans inter_subset_right))))]
    congr 1
    ext x
    exact (max_zero_sub_max_neg_zero_eq_self (f x)).symm
  simpa only [heq] using htpos.sub htneg

end Distribution
