/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComass.Measure.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.Smul

/-!
# Vague mass convergence under vanishing comass distortion

Two-sided comparison of a smoothly varying comass with the reference norm on an arbitrary set
compares the corresponding restricted mass measures by the same factor. When the comparison
factors tend to one,
vague convergence of the reference mass measures implies vague convergence of the varying
comass mass measures.

Adapted from Riccardo Brasca's `VariableComassMeasureConvergence.lean` in ColdingMinicozziTheory
at commit `ba6f65bfe13f`:
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/ba6f65bfe13f
-/

public noncomputable section

open Filter MeasureTheory Set TestFunction TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω : Opens E} {n : ℕ∞} [MeasurableSpace E] [BorelSpace E]

local notation "Test" => 𝓓^{n}(Ω, F)

private theorem restrict_massMeasureOfLinearEquivField_le_smul_of_isOpen
    (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {U : Set E} (hU : IsOpen U) {c : ℝ≥0} (hc : 0 < c)
    (hcomp : ∀ x ∈ U ∩ (Ω : Set E), ∀ v, ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    (massMeasureOfLinearEquivField B hB' T).restrict (Subtype.val ⁻¹' U) ≤
      c • (massMeasure T).restrict (Subtype.val ⁻¹' U) := by
  by_cases hT : HasLocallyFiniteMass T
  swap
  · have hT' : ¬ HasLocallyFiniteMass (mapLinearEquivField B hB' T) :=
      mt (hasLocallyFiniteMass_mapLinearEquivField_iff B hB' T).1 hT
    simp [massMeasureOfLinearEquivField_def, massMeasure_of_not_hasLocallyFiniteMass hT,
      massMeasure_of_not_hasLocallyFiniteMass hT']
  rw [← Measure.restrict_smul]
  refine Measure.OuterRegular.restrict_le_restrict_of_isOpen
    (hU.preimage continuous_subtypeVal) fun V hV hVU ↦ ?_
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
  have heq : Subtype.val ⁻¹' (O ∩ U) = (Subtype.val ⁻¹' O : Set Ω) :=
    preimage_inter.trans (inter_eq_left.mpr hVU)
  rw [← heq, smul_apply, ENNReal.smul_def, smul_eq_mul,
    massMeasureOfLinearEquivField_preimage_coe hT B hB' (hO.inter hU),
    massMeasure_preimage_coe hT (hO.inter hU), ← localMassWithComass_normSeminorm]
  exact localMassWithComass_le_mul hc T fun x hx v ↦ by simpa using hcomp x ⟨hx.1.2, hx.2⟩ v

/-- A bound of the reference norm by the comass on a set gives the same upper bound for
the restricted comass mass measure in terms of the reference mass measure. -/
theorem restrict_massMeasureOfLinearEquivField_le_smul
    (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {A : Set Ω} {c : ℝ≥0}
    (hcomp : ∀ x ∈ A, ∀ v, ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    (massMeasureOfLinearEquivField B hB' T).restrict A ≤ c • (massMeasure T).restrict A := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ c) with hc | hc
  · subst c
    by_cases hA : A = ∅
    · simp [hA]
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hA
    have hz (v : F) : v = 0 := norm_le_zero_iff.mp (by simpa using hcomp x hx v)
    have hT0 : T = 0 := by
      ext φ
      have hφ : φ = 0 := by ext y; simpa using hz (φ y)
      simp [hφ]
    subst T
    simp [massMeasureOfLinearEquivField_def]
  refine Measure.le_smul_of_forall_lt_le_smul hc fun d hcd ↦ ?_
  let O : Set Ω := {x | ‖(B x).symm.toContinuousLinearMap‖ < (d : ℝ)}
  have hO : IsOpen O :=
    isOpen_lt (continuousOn_iff_continuous_domRestrict.1 hB'.continuousOn.norm) continuous_const
  let V : Set Ω := Subtype.val ⁻¹' (Subtype.val '' O)
  have hAO : A ⊆ V := by
    intro x hx
    have hd' : (c : ℝ) < d := by exact_mod_cast hcd
    refine ⟨x, ((B x).symm.toContinuousLinearMap.opNorm_le_bound c.coe_nonneg
      (fun v ↦ ?_)).trans_lt hd', rfl⟩
    simpa using hcomp x hx ((B x).symm v)
  have h : (massMeasureOfLinearEquivField B hB' T).restrict V ≤ d • (massMeasure T).restrict V :=
    restrict_massMeasureOfLinearEquivField_le_smul_of_isOpen T B hB'
      (Ω.isOpen.isOpenMap_subtypeVal _ hO) (c := d) (hc.trans hcd) (by
      rintro _ ⟨⟨x, hx, rfl⟩, _⟩ v
      simpa using ((B x).symm.toContinuousLinearMap.le_opNorm (B x v)).trans
        (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)))
  have hh := Measure.restrict_mono (subset_rfl (a := A)) h
  rwa [Measure.restrict_smul, Measure.restrict_restrict_of_subset hAO,
    Measure.restrict_restrict_of_subset hAO] at hh

/-- A bound of the comass by the reference norm on a set gives an upper bound for the
restricted reference mass measure in terms of the comass mass measure. -/
theorem restrict_massMeasure_le_smul_massMeasureOfLinearEquivField
    (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {A : Set Ω} {c : ℝ≥0}
    (hcomp : ∀ x ∈ A, ∀ v, ‖B x v‖ ≤ (c : ℝ) * ‖v‖) :
    (massMeasure T).restrict A ≤ c • (massMeasureOfLinearEquivField B hB' T).restrict A := by
  let : CompleteSpace F :=
    (completeSpace_congr (e := (B 0).toEquiv) (B 0).isUniformEmbedding).2 inferInstance
  have hB : ContDiffOn ℝ n (fun x ↦ (B x).symm.symm.toContinuousLinearMap) Ω := by
    simpa only [ContinuousLinearEquiv.symm_symm] using
      TauCeti.contDiffOn_toContinuousLinearMap_of_contDiffOn_symm B hB'
  have h := restrict_massMeasureOfLinearEquivField_le_smul
    (mapLinearEquivField B hB' T) (fun x ↦ (B x).symm)
    hB (A := A) (c := c) (by
      intro x hx v
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hcomp x hx ((B x).symm v))
  rw [massMeasureOfLinearEquivField_def (fun x ↦ (B x).symm) hB (mapLinearEquivField B hB' T),
    mapLinearEquivField_symm_mapLinearEquivField B hB hB' T] at h
  rwa [massMeasureOfLinearEquivField_def]

section Convergence

variable {ι : Type*} {l : Filter ι} {T : ι → 𝓓^{n}(Ω, F) →L[ℝ] ℝ} {μ : Measure Ω}
  {B : ι → E → F ≃L[ℝ] G}
  (hB' : ∀ i, ContDiffOn ℝ n (fun x ↦ (B i x).symm.toContinuousLinearMap) Ω)
  (hcomp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
    ∃ c : ι → ℝ≥0, Tendsto c l (𝓝 1) ∧ ∀ᶠ i in l,
      ∀ x ∈ K, ∀ v, ‖B i x v‖ ≤ (c i : ℝ) * ‖v‖ ∧ ‖v‖ ≤ (c i : ℝ) * ‖B i x v‖)
  (hconv : ∀ f : C_c(Ω, ℝ),
    Tendsto (fun i ↦ ∫ x, f x ∂massMeasure (T i)) l (𝓝 (∫ x, f x ∂μ)))

include hcomp hconv in
private theorem tendsto_integral_massMeasureOfLinearEquivField_of_tendsto_massMeasure_nonneg
    (f : C_c(Ω, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun i ↦ ∫ x, f x ∂massMeasureOfLinearEquivField (B i) (hB' i) (T i)) l
      (𝓝 (∫ x, f x ∂μ)) := by
  let K : Set E := Subtype.val '' tsupport f
  have hK : IsCompact K := f.hasCompactSupport.image continuous_subtypeVal
  have hKΩ : K ⊆ (Ω : Set E) := by rintro _ ⟨x, _, rfl⟩; exact x.property
  obtain ⟨c, hc, hcmp⟩ := hcomp K hK hKΩ
  have hineq : ∀ᶠ i in l,
      (c i : ℝ)⁻¹ * (∫ x, f x ∂massMeasure (T i)) ≤
        (∫ x, f x ∂massMeasureOfLinearEquivField (B i) (hB' i) (T i)) ∧
      (∫ x, f x ∂massMeasureOfLinearEquivField (B i) (hB' i) (T i)) ≤
        (c i : ℝ) * (∫ x, f x ∂massMeasure (T i)) := by
    filter_upwards [hcmp, hc.eventually (lt_mem_nhds zero_lt_one)] with i hi hci
    let ν := massMeasureOfLinearEquivField (B i) (hB' i) (T i)
    have hupper := restrict_massMeasureOfLinearEquivField_le_smul (T i) (B i) (hB' i)
      (A := tsupport f) (c := c i) fun x hx v ↦ (hi x ⟨x, hx, rfl⟩ v).2
    have hlower := restrict_massMeasure_le_smul_massMeasureOfLinearEquivField (T i) (B i)
      (hB' i) (A := tsupport f) (c := c i) fun x hx v ↦ (hi x ⟨x, hx, rfl⟩ v).1
    have hup := integral_mono_measure (f := f) hupper (Eventually.of_forall hf)
      (((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).restrict :
        Integrable f ((massMeasure (T i)).restrict (tsupport f))).smul_measure_nnreal)
    have hlow := integral_mono_measure (f := f) hlower (Eventually.of_forall hf)
      (((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).restrict :
        Integrable f (ν.restrict (tsupport f))).smul_measure_nnreal)
    rw [integral_smul_nnreal_measure, setIntegral_tsupport, setIntegral_tsupport,
      NNReal.smul_def] at hup hlow
    have hc' : 0 < (c i : ℝ) := by exact_mod_cast hci
    exact ⟨(inv_mul_le_iff₀ hc').2 hlow, hup⟩
  have hc' : Tendsto (fun i ↦ (c i : ℝ)) l (𝓝 1) := by
    simpa only [NNReal.coe_one] using NNReal.tendsto_coe.mpr hc
  have hlo := (hc'.inv₀ one_ne_zero).mul (hconv f)
  have hup := hc'.mul (hconv f)
  simp only [inv_one, one_mul] at hlo hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (hineq.mono fun _ h ↦ h.1) (hineq.mono fun _ h ↦ h.2)

include hcomp hconv in
/-- If the varying comasses become uniformly close to the reference norm on every compact
set, vague convergence of the reference mass measures implies vague convergence of the actual
comass mass measures. -/
theorem tendsto_integral_massMeasureOfLinearEquivField_of_tendsto_massMeasure
    (f : C_c(Ω, ℝ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂massMeasureOfLinearEquivField (B i) (hB' i) (T i)) l
      (𝓝 (∫ x, f x ∂μ)) := by
  let p := f.nnrealPart.toReal
  let q := (-f).nnrealPart.toReal
  have heq (ν : Measure Ω) [IsFiniteMeasureOnCompacts ν] :
      (∫ x, p x ∂ν) - (∫ x, q x ∂ν) = ∫ x, f x ∂ν := by
    have hpν : Integrable (fun x ↦ p x) ν :=
      p.continuous.integrable_of_hasCompactSupport p.hasCompactSupport
    have hqν : Integrable (fun x ↦ q x) ν :=
      q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport
    rw [← integral_sub hpν hqν]
    simp only [p, q, ← CompactlySupportedContinuousMap.sub_apply,
      CompactlySupportedContinuousMap.nnrealPart_sub_nnrealPart_neg]
  have h1 := (tendsto_integral_massMeasureOfLinearEquivField_of_tendsto_massMeasure_nonneg
    hB' hcomp hconv p CompactlySupportedContinuousMap.toReal_nonneg).sub (hconv p)
  have h2 := (tendsto_integral_massMeasureOfLinearEquivField_of_tendsto_massMeasure_nonneg
    hB' hcomp hconv q CompactlySupportedContinuousMap.toReal_nonneg).sub (hconv q)
  have hdiff : Tendsto (fun i ↦ (∫ x, f x ∂massMeasureOfLinearEquivField (B i) (hB' i) (T i)) -
      (∫ x, f x ∂massMeasure (T i))) l (𝓝 0) := by
    have h := h1.sub h2
    simp only [sub_self] at h
    convert h using 1
    ext i
    rw [← heq (massMeasureOfLinearEquivField (B i) (hB' i) (T i)), ← heq (massMeasure (T i))]
    ring
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hconv f)

end Convergence

end Distribution
