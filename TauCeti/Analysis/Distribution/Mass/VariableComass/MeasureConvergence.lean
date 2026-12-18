/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComass.Measure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Thickening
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

Adapted from Riccardo Brasca's
[ColdingMinicozziTheory varying-comass measure convergence formalization](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/ba6f65bfe13fcd3a36b3510892e53e6cead49d4f/ForTauCeti/Analysis/Distribution/Mass/VariableComassMeasureConvergence.lean).
-/

public noncomputable section

open Filter MeasureTheory Metric Set TestFunction TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {Ω : Opens E} {n : ℕ∞} [MeasurableSpace E] [BorelSpace E]

local notation "Test" => 𝓓^{n}(Ω, F)

private theorem restrict_massMeasures_le_smul_of_isOpen (T : Test →L[ℝ] ℝ)
    (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {U : Set E} (hU : IsOpen U) {c : ℝ≥0} (hc : 0 < c)
    (hcomp : ∀ x ∈ U, ∀ v, ‖B x v‖ ≤ (c : ℝ) * ‖v‖ ∧ ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    let A : Set Ω := Subtype.val ⁻¹' U
    (massMeasureOfLinearEquivField B hB' T).restrict A ≤ c • (massMeasure T).restrict A ∧
      (massMeasure T).restrict A ≤ c • (massMeasureOfLinearEquivField B hB' T).restrict A := by
  by_cases hT : HasLocallyFiniteMass T
  swap
  · have hT' : ¬ HasLocallyFiniteMass (comapLinearEquivField B hB' T) :=
      mt (hasLocallyFiniteMass_comapLinearEquivField_iff B hB' T).1 hT
    simp [massMeasureOfLinearEquivField_def, massMeasure_of_not_hasLocallyFiniteMass hT,
      massMeasure_of_not_hasLocallyFiniteMass hT']
  let A : Set Ω := Subtype.val ⁻¹' U
  let μ := massMeasure T
  let ν := massMeasureOfLinearEquivField B hB' T
  have hVo (V : Set Ω) (hV : IsOpen V) (hVA : V ⊆ A) :
      ν V ≤ (c • μ) V ∧ μ V ≤ (c • ν) V := by
    obtain ⟨G, hG, rfl⟩ := isOpen_induced_iff.1 hV
    have heq : Subtype.val ⁻¹' (G ∩ U) = (Subtype.val ⁻¹' G : Set Ω) :=
      preimage_inter.trans (inter_eq_left.mpr hVA)
    rw [← heq]
    dsimp only [μ, ν]
    rw [smul_apply, smul_apply,
      massMeasureOfLinearEquivField_preimage_coe hT B hB' (hG.inter hU),
      massMeasure_preimage_coe hT (hG.inter hU), ← localMassWithComass_normSeminorm]
    exact ⟨localMassWithComass_le_mul hc T fun x hx v ↦ by simpa using (hcomp x hx.2 v).2,
      localMassWithComass_le_mul hc T fun x hx v ↦ by simpa using (hcomp x hx.2 v).1⟩
  exact ⟨Measure.restrict_le_smul_restrict_of_isOpen (hU.preimage continuous_subtypeVal)
    fun V hV hVA ↦ (hVo V hV hVA).1,
    Measure.restrict_le_smul_restrict_of_isOpen (hU.preimage continuous_subtypeVal)
      fun V hV hVA ↦ (hVo V hV hVA).2⟩

private theorem restrict_massMeasures_le_smul_of_pos
    (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {A : Set Ω} {c : ℝ≥0} (hc : 0 < c)
    (hcomp : ∀ x ∈ A, ∀ v, ‖B x v‖ ≤ (c : ℝ) * ‖v‖ ∧ ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    (massMeasureOfLinearEquivField B hB' T).restrict A ≤ c • (massMeasure T).restrict A ∧
      (massMeasure T).restrict A ≤ c • (massMeasureOfLinearEquivField B hB' T).restrict A := by
  have hB : ContDiffOn ℝ n (fun x ↦ (B x).toContinuousLinearMap) Ω :=
    TauCeti.contDiffOn_toContinuousLinearMap_of_contDiffOn_symm B hB'
  have hd (d : ℝ≥0) (hcd : c < d) :
      (massMeasureOfLinearEquivField B hB' T).restrict A ≤ d • (massMeasure T).restrict A ∧
        (massMeasure T).restrict A ≤ d • (massMeasureOfLinearEquivField B hB' T).restrict A := by
    let O : Set Ω := {x | ‖(B x).toContinuousLinearMap‖ < (d : ℝ) ∧
      ‖(B x).symm.toContinuousLinearMap‖ < (d : ℝ)}
    have hO : IsOpen O := by
      exact (isOpen_lt (continuousOn_iff_continuous_domRestrict.1
        hB.continuousOn.norm) continuous_const).inter
          (isOpen_lt (continuousOn_iff_continuous_domRestrict.1 hB'.continuousOn.norm)
            continuous_const)
    have hAO : A ⊆ Subtype.val ⁻¹' (Subtype.val '' O) := by
      intro x hx
      have hd' : (c : ℝ) < d := by exact_mod_cast hcd
      exact ⟨x, ⟨((B x).toContinuousLinearMap.opNorm_le_bound c.coe_nonneg
          (fun v ↦ (hcomp x hx v).1)).trans_lt hd',
        ((B x).symm.toContinuousLinearMap.opNorm_le_bound c.coe_nonneg
          (fun v ↦ by simpa using (hcomp x hx ((B x).symm v)).2)).trans_lt hd'⟩, rfl⟩
    have H := restrict_massMeasures_le_smul_of_isOpen T B hB'
      (Ω.isOpen.isOpenMap_subtypeVal _ hO) (c := d) (hc.trans hcd) (by
        rintro _ ⟨x, hx, rfl⟩ v
        exact ⟨((B x).toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hx.1.le (norm_nonneg _)), by
          simpa using ((B x).symm.toContinuousLinearMap.le_opNorm (B x v)).trans
            (mul_le_mul_of_nonneg_right hx.2.le (norm_nonneg _))⟩)
    let V : Set Ω := Subtype.val ⁻¹' (Subtype.val '' O)
    have restrict (μ ν : Measure Ω) (h : μ.restrict V ≤ d • ν.restrict V) :
        μ.restrict A ≤ d • ν.restrict A := by
      have hh := Measure.restrict_mono (subset_rfl (a := A)) h
      rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset hAO,
        Measure.restrict_restrict_of_subset hAO] at hh
      exact hh
    exact ⟨restrict _ _ H.1, restrict _ _ H.2⟩
  exact ⟨Measure.le_smul_of_forall_lt_le_smul hc fun d hd' ↦ (hd d hd').1,
    Measure.le_smul_of_forall_lt_le_smul hc fun d hd' ↦ (hd d hd').2⟩

/-- Two-sided comparison of the comass and reference norm on a set compares the restrictions of
its mass measures by the same factor. -/
theorem restrict_massMeasureOfLinearEquivField_le_smul_and_restrict_massMeasure_le_smul
    (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {A : Set Ω} {c : ℝ≥0}
    (hcomp : ∀ x ∈ A, ∀ v, ‖B x v‖ ≤ (c : ℝ) * ‖v‖ ∧ ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    (massMeasureOfLinearEquivField B hB' T).restrict A ≤ c • (massMeasure T).restrict A ∧
      (massMeasure T).restrict A ≤ c • (massMeasureOfLinearEquivField B hB' T).restrict A := by
  by_cases hc : 0 < c
  swap
  · have hc0 : c = 0 := le_antisymm (le_of_not_gt hc) zero_le
    subst c
    by_cases hA : A = ∅
    · simp [hA]
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hA
    have hz (v : F) : v = 0 := norm_le_zero_iff.mp (by simpa using (hcomp x hx v).2)
    have hT0 : T = 0 := by
      ext φ
      have hφ : φ = 0 := by ext y; exact hz (φ y)
      simp [hφ]
    subst T
    simp [massMeasureOfLinearEquivField_def]
  exact restrict_massMeasures_le_smul_of_pos T B hB' hc hcomp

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
    [FiniteDimensional ℝ E] (f : C_c(Ω, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun i ↦ ∫ x, f x ∂massMeasureOfLinearEquivField (B i) (hB' i) (T i)) l
      (𝓝 (∫ x, f x ∂μ)) := by
  let K : Set E := Subtype.val '' tsupport f
  have hK : IsCompact K := f.hasCompactSupport.image continuous_subtypeVal
  have hKΩ : K ⊆ (Ω : Set E) := by rintro _ ⟨x, _, rfl⟩; exact x.property
  obtain ⟨ε, hε, hKε⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  let U := thickening ε K
  let A : Set Ω := Subtype.val ⁻¹' U
  have hUA : tsupport f ⊆ A := fun x hx ↦ self_subset_thickening hε K ⟨x, hx, rfl⟩
  have heq (ν : Measure Ω) : (∫ x in A, f x ∂ν) = ∫ x, f x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hUA h))
  obtain ⟨c, hc, hcmp⟩ := hcomp _ hK.cthickening hKε
  have hineq : ∀ᶠ i in l,
      (c i : ℝ)⁻¹ * (∫ x, f x ∂massMeasure (T i)) ≤
        (∫ x, f x ∂massMeasureOfLinearEquivField (B i) (hB' i) (T i)) ∧
      (∫ x, f x ∂massMeasureOfLinearEquivField (B i) (hB' i) (T i)) ≤
        (c i : ℝ) * (∫ x, f x ∂massMeasure (T i)) := by
    filter_upwards [hcmp, hc.eventually (lt_mem_nhds zero_lt_one)] with i hi hci
    let ν := massMeasureOfLinearEquivField (B i) (hB' i) (T i)
    have hcmp' := restrict_massMeasureOfLinearEquivField_le_smul_and_restrict_massMeasure_le_smul
      (T i) (B i) (hB' i)
      (A := A) (c := c i)
      (fun x hx v ↦ hi x (thickening_subset_cthickening ε K hx) v)
    have hup := integral_mono_measure (f := f) hcmp'.1 (Eventually.of_forall hf)
      (((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).restrict :
        Integrable f ((massMeasure (T i)).restrict A)).smul_measure_nnreal)
    have hlow := integral_mono_measure (f := f) hcmp'.2 (Eventually.of_forall hf)
      (((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).restrict :
        Integrable f (ν.restrict A)).smul_measure_nnreal)
    rw [integral_smul_nnreal_measure, heq, heq, NNReal.smul_def] at hup hlow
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
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simpa only [massMeasureOfLinearEquivField_def, massMeasure_eq_zero_of_not_finiteDimensional hE]
      using hconv f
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
