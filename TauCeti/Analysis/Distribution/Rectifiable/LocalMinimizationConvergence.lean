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

Regional mass convergence for currents with locally finite mass gives convergence of their
mass measures against continuous tests compactly supported in the comparison region. The
layer-cake formula reduces this to convergence on the open superlevel sets of the test.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set TestFunction Topology TopologicalSpace
open scoped Distributions ENNReal Topology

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
private theorem tendsto_integral_massMeasure_of_nonneg {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]}
    (hT : HasLocallyFiniteMass T) (hTn : ∀ n, HasLocallyFiniteMass (Tn n)) {U : Set E}
    (hmass : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
      Tendsto (fun n ↦ localMass (Tn n) W) atTop (𝓝 (localMass T W)))
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U ∩ (Ω : Set E)) (hnn : ∀ x, 0 ≤ f x) :
    Tendsto (fun n ↦ ∫ x : Ω, f x ∂massMeasure (Tn n)) atTop
      (𝓝 (∫ x : Ω, f x ∂massMeasure T)) := by
  let A : ℝ → Set E := fun t ↦ {x | t < f x}
  have hAopen (t : ℝ) : IsOpen (A t) := isOpen_lt continuous_const hf
  have hA (t : ℝ) (ht : 0 ≤ t) : closure (A t) ⊆ tsupport f :=
    closure_minimal (fun x hx ↦ subset_tsupport f (ne_of_gt (ht.trans_lt hx))) isClosed_closure
  have hF (S : 𝒞[k]) (hS : HasLocallyFiniteMass S) (t : ℝ) :
      massMeasure S ((Subtype.val : Ω → E) ⁻¹' A t) = localMass S (A t) :=
    massMeasure_preimage_coe hS (hAopen t)
  have hfinite (S : 𝒞[k]) (hS : HasLocallyFiniteMass S) (t : ℝ) (ht : 0 ≤ t) :
      localMass S (A t) ≠ ∞ :=
    ne_top_of_le_ne_top
      ((hasLocallyFiniteMass_iff_localMass_ne_top _).1 hS _ hfc
        (hfs.trans inter_subset_right))
      (localMass_mono (subset_closure.trans (hA t ht)))
  have hlevels (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n ↦ (massMeasure (Tn n)).real ((Subtype.val : Ω → E) ⁻¹' A t))
        atTop (𝓝 ((massMeasure T).real ((Subtype.val : Ω → E) ⁻¹' A t))) := by
    simp only [Measure.real, hF T hT, fun n ↦ hF (Tn n) (hTn n)]
    exact (ENNReal.tendsto_toReal (hfinite T hT t ht)).comp
      (hmass (A t) (hAopen t) (hfc.of_isClosed_subset isClosed_closure (hA t ht))
        ((hA t ht).trans hfs))
  obtain ⟨D, hD⟩ := (hlevels 0 le_rfl).bddAbove_range
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  let v : ℝ → Set Ω := fun t ↦ (Subtype.val : Ω → E) ⁻¹' A t
  have hcompact := hasCompactSupport_comp_coe hfc (hfs.trans inter_subset_right)
  have hlayer (S : 𝒞[k]) :
      (∫ x : Ω, f x ∂massMeasure S) = ∫ t in Ioc 0 M, (massMeasure S).real (v t) := by
    have hc : Continuous (fun x : Ω ↦ f x) := hf.comp continuous_subtypeVal
    exact integral_eq_setIntegral_meas_lt_of_bound
      (hc.integrable_of_hasCompactSupport hcompact) (fun x ↦ hnn x)
      (fun x ↦ (le_abs_self (f x)).trans (hM x))
  simp only [hlayer]
  refine tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 M))
    (fun _ ↦ D) ?_ (integrable_const _) ?_ ?_
  · intro n
    have hmono : Antitone (fun t ↦ massMeasure (Tn n) (v t)) :=
      fun _ _ h ↦ measure_mono fun _ hx ↦ h.trans_lt hx
    exact (ENNReal.measurable_toReal.comp hmono.measurable).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change ‖(massMeasure (Tn n) (v t)).toReal‖ ≤ D
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (by rw [hF (Tn n) (hTn n) 0]; exact hfinite _ (hTn n) 0 le_rfl)
      (measure_mono fun _ hx ↦ ht.1.trans hx)).trans (hD (mem_range_self n))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hlevels t ht.1.le

omit [FiniteDimensional ℝ E] in
/-- Convergence of local masses on all relatively compact open comparison regions gives
convergence of the mass measures against continuous tests compactly supported there. -/
theorem tendsto_integral_massMeasure_of_tendsto_localMass {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]}
    (hT : HasLocallyFiniteMass T) (hTn : ∀ n, HasLocallyFiniteMass (Tn n)) {U : Set E}
    (hmass : ∀ W : Set E, IsOpen W → IsCompact (closure W) → closure W ⊆ U ∩ (Ω : Set E) →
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
  have htpos := tendsto_integral_massMeasure_of_nonneg hT hTn hmass hcontpos hcpos
    (hpos.trans hfs) (fun x ↦ le_max_right _ _)
  have htneg := tendsto_integral_massMeasure_of_nonneg hT hTn hmass hcontneg hcneg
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

/-- Supported integral recovery with small residual gives convergence of the mass measures
against continuous tests compactly supported in the minimization region. -/
theorem tendsto_integral_massMeasure_of_integral_recovery
    {T : 𝒞[k]} {Tn : ℕ → 𝒞[k]} {U : Set E}
    (hTn : ∀ i, IsLocallyMassMinimizingOn (Tn i) U) (hT : IsLocallyIntegral T)
    (hweak : ∀ φ, Tendsto (fun i ↦ Tn i φ) atTop (𝓝 (T φ)))
    (hrecovery : ∀ W : Set E, IsOpen W → IsCompact (closure W) →
      closure W ⊆ U ∩ (Ω : Set E) →
      ∃ (Q : ℕ → 𝒞[k + 1]) (R : ℕ → 𝒞[k]),
        (∀ i, IsCompactlySupportedIntegralCurrent (Q i)) ∧ (∀ i, dsupport (Q i) ⊆ W) ∧
        (∀ i, Tn i + Q i ∘L extDerivCLM = T + R i) ∧
        Tendsto (fun i ↦ localMass (R i) W) atTop (𝓝 0))
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ U ∩ (Ω : Set E)) :
    Tendsto (fun n ↦ ∫ x : Ω, f x ∂massMeasure (Tn n)) atTop
      (𝓝 (∫ x : Ω, f x ∂massMeasure T)) := by
  refine tendsto_integral_massMeasure_of_tendsto_localMass
    hT.isIntegerRectifiable.hasLocallyFiniteMass
    (fun n ↦ (hTn n).isLocallyIntegral.isIntegerRectifiable.hasLocallyFiniteMass) ?_ hf hfc hfs
  intro W hWo hWc hW
  obtain ⟨Q, R, hQ, hQW, hdecomp, hR⟩ := hrecovery W hWo hWc hW
  exact tendsto_localMass_of_tendsto_apply_of_add_boundary_eq hTn hweak
    hWo hWc hW hQ hQW hdecomp hR

end Distribution
