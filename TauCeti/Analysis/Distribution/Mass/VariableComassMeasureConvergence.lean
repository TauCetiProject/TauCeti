/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComassMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Vague mass convergence under vanishing comass distortion

Two-sided comparison of smoothly varying comasses on a relatively compact open neighbourhood
compares the corresponding restricted mass measures. When the comparison factors tend to one,
vague convergence of the reference mass measures implies vague convergence of the varying
comass mass measures.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TestFunction TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal NNReal Topology

namespace Distribution

private theorem restrict_le_smul_restrict_of_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X} [ν.OuterRegular]
    {U : Set X} (hU : IsOpen U) {c : ℝ≥0}
    (h : ∀ V, IsOpen V → V ⊆ U → μ V ≤ (c • ν) V) :
    μ.restrict U ≤ c • ν.restrict U := by
  refine Measure.le_iff'.2 fun A ↦ ?_
  rw [Measure.restrict_apply' hU.measurableSet, smul_apply,
    Measure.restrict_apply' hU.measurableSet, ← smul_apply]
  rw [(A ∩ U).measure_eq_iInf_isOpen (c • ν)]
  refine le_iInf fun V ↦ le_iInf fun hAV ↦ le_iInf fun hVo ↦ ?_
  exact (measure_mono (subset_inter hAV inter_subset_right)).trans
    ((h (V ∩ U) (hVo.inter hU) inter_subset_right).trans (measure_mono inter_subset_left))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {n : ℕ∞} [MeasurableSpace E] [BorelSpace E]

local notation "Test" => 𝓓^{n}(Ω, F)

private theorem restrict_massMeasureWithComass_compare_of_isOpen (T : Test →L[ℝ] ℝ)
    (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {U : Set E} (hU : IsOpen U) {c : ℝ≥0}
    (hcomp : ∀ x ∈ U, ∀ v, ‖B x v‖ ≤ (c : ℝ) * ‖v‖ ∧ ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    let A : Set Ω := Subtype.val ⁻¹' U
    (massMeasureWithComass B hB' T).restrict A ≤ c • (massMeasure T).restrict A ∧
      (massMeasure T).restrict A ≤ c • (massMeasureWithComass B hB' T).restrict A := by
  by_cases hT : HasLocallyFiniteMass T
  swap
  · have hT' : ¬ HasLocallyFiniteMass (transportComass B hB' T) :=
      mt (hasLocallyFiniteMass_transportComass_iff B hB' T).1 hT
    simp [massMeasureWithComass, massMeasure_of_not_hasLocallyFiniteMass hT,
      massMeasure_of_not_hasLocallyFiniteMass hT']
  by_cases hc : 0 < c
  swap
  · have hc0 : c = 0 := le_antisymm (le_of_not_gt hc) zero_le
    subst c
    by_cases hUe : U = ∅
    · simp [hUe]
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hUe
    have hz (v : F) : v = 0 := norm_le_zero_iff.mp (by simpa using (hcomp x hx v).2)
    have hT0 : T = 0 := by
      ext φ
      have hφ : φ = 0 := by ext y; exact hz (φ y)
      simp [hφ]
    subst T
    have hmass0 := massMeasure_smul (0 : ℝ) (0 : Test →L[ℝ] ℝ)
    simp only [zero_smul, eNorm_zero] at hmass0
    simp [massMeasureWithComass, transportComass, hmass0]
  let A : Set Ω := Subtype.val ⁻¹' U
  let μ := massMeasure T
  let ν := massMeasureWithComass B hB' T
  have hν : ν.OuterRegular := by
    change (massMeasure (transportComass B hB' T)).OuterRegular
    infer_instance
  have hVo (V : Set Ω) (hV : IsOpen V) (hVA : V ⊆ A) :
      ν V ≤ (c • μ) V ∧ μ V ≤ (c • ν) V := by
    obtain ⟨G, hG, rfl⟩ := isOpen_induced_iff.1 hV
    have heq : Subtype.val ⁻¹' (G ∩ U) = (Subtype.val ⁻¹' G : Set Ω) :=
      preimage_inter.trans (inter_eq_left.mpr hVA)
    rw [← heq]
    dsimp only [μ, ν]
    rw [smul_apply, smul_apply,
      massMeasureWithComass_preimage_coe hT B hB' (hG.inter hU),
      massMeasure_preimage_coe hT (hG.inter hU), ← localMassWithComass_normSeminorm]
    exact ⟨localMassWithComass_le_mul hc T fun x hx v ↦ (hcomp x hx.2 v).2,
      localMassWithComass_le_mul hc T fun x hx v ↦ (hcomp x hx.2 v).1⟩
  exact ⟨restrict_le_smul_restrict_of_isOpen (hU.preimage continuous_subtypeVal)
    fun V hV hVA ↦ (hVo V hV hVA).1,
    restrict_le_smul_restrict_of_isOpen (hU.preimage continuous_subtypeVal)
      fun V hV hVA ↦ (hVo V hV hVA).2⟩


private theorem le_smul_of_forall_gt {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {c : ℝ≥0} (hc : 0 < c) (h : ∀ d > c, μ ≤ d • ν) : μ ≤ c • ν := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [smul_apply]
  change μ A ≤ (c : ℝ≥0∞) * ν A
  have hlim : Tendsto (fun d : ℝ≥0 ↦ (d : ℝ≥0∞) * ν A) (𝓝[>] c) (𝓝 ((c : ℝ≥0∞) * ν A)) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| (ENNReal.continuousAt_mul_const
      (Or.inr (by exact_mod_cast hc.ne'))).comp ENNReal.continuous_coe.continuousAt
  refine ge_of_tendsto hlim <| eventually_mem_nhdsWithin.mono fun d hd ↦ ?_
  have hle := Measure.le_iff.1 (h d hd) A hA
  rw [smul_apply] at hle
  exact hle

/-- Two-sided comparison of the comass and reference norm on a set compares the restrictions of
its mass measures by the same factor. -/
theorem restrict_massMeasureWithComass_compare (T : Test →L[ℝ] ℝ) (B : E → F ≃L[ℝ] F)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    {A : Set Ω} {c : ℝ≥0}
    (hcomp : ∀ x ∈ A, ∀ v, ‖B x v‖ ≤ (c : ℝ) * ‖v‖ ∧ ‖v‖ ≤ (c : ℝ) * ‖B x v‖) :
    (massMeasureWithComass B hB' T).restrict A ≤ c • (massMeasure T).restrict A ∧
      (massMeasure T).restrict A ≤ c • (massMeasureWithComass B hB' T).restrict A := by
  by_cases hc : 0 < c
  swap
  · have hc0 : c = 0 := le_antisymm (le_of_not_gt hc) zero_le
    subst c
    by_cases hA : A = ∅
    · simp [hA]
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hA
    have hz (v : F) : v = 0 := norm_le_zero_iff.mp (by simpa using (hcomp x hx v).2)
    have hcomp' (y : E) (_ : y ∈ (Set.univ : Set E)) (v : F) :
        ‖B y v‖ ≤ ((0 : ℝ≥0) : ℝ) * ‖v‖ ∧ ‖v‖ ≤ ((0 : ℝ≥0) : ℝ) * ‖B y v‖ := by
      simp [hz v]
    obtain ⟨hl, hr⟩ := restrict_massMeasureWithComass_compare_of_isOpen T B hB'
      isOpen_univ hcomp'
    simp only [preimage_univ, Measure.restrict_univ, zero_smul] at hl hr
    exact ⟨by simpa using Measure.restrict_mono (subset_rfl (a := A)) hl,
      by simpa using Measure.restrict_mono (subset_rfl (a := A)) hr⟩
  have hd (d : ℝ≥0) (hcd : c < d) :
      (massMeasureWithComass B hB' T).restrict A ≤ d • (massMeasure T).restrict A ∧
        (massMeasure T).restrict A ≤ d • (massMeasureWithComass B hB' T).restrict A := by
    let O : Set Ω := {x | ‖(B x).toContinuousLinearMap‖ < (d : ℝ) ∧
      ‖(B x).symm.toContinuousLinearMap‖ < (d : ℝ)}
    have hO : IsOpen O := by
      exact (isOpen_lt (continuousOn_iff_continuous_domRestrict.1
        (contDiffOn_forward_of_inverse B hB').continuousOn.norm) continuous_const).inter
          (isOpen_lt (continuousOn_iff_continuous_domRestrict.1 hB'.continuousOn.norm)
            continuous_const)
    have hAO : A ⊆ Subtype.val ⁻¹' (Subtype.val '' O) := by
      intro x hx
      have hd' : (c : ℝ) < d := by exact_mod_cast hcd
      exact ⟨x, ⟨((B x).toContinuousLinearMap.opNorm_le_bound c.coe_nonneg
          (fun v ↦ (hcomp x hx v).1)).trans_lt hd',
        ((B x).symm.toContinuousLinearMap.opNorm_le_bound c.coe_nonneg
          (fun v ↦ by simpa using (hcomp x hx ((B x).symm v)).2)).trans_lt hd'⟩, rfl⟩
    have H := restrict_massMeasureWithComass_compare_of_isOpen T B hB'
      (Ω.isOpen.isOpenMap_subtypeVal _ hO) (c := d) (by
        rintro _ ⟨x, hx, rfl⟩ v
        exact ⟨((B x).toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hx.1.le (norm_nonneg _)), by
          simpa using ((B x).symm.toContinuousLinearMap.le_opNorm (B x v)).trans
            (mul_le_mul_of_nonneg_right hx.2.le (norm_nonneg _))⟩)
    let V : Set Ω := Subtype.val ⁻¹' (Subtype.val '' O)
    have restrict (μ ν : Measure Ω) (h : μ.restrict V ≤ d • ν.restrict V) :
        μ.restrict A ≤ d • ν.restrict A := by
      have hh := Measure.restrict_mono (subset_rfl (a := A)) h
      rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset (show A ⊆ V from hAO),
        Measure.restrict_restrict_of_subset (show A ⊆ V from hAO)] at hh
      exact hh
    exact ⟨restrict _ _ H.1, restrict _ _ H.2⟩
  exact ⟨le_smul_of_forall_gt hc fun d hd' ↦ (hd d hd').1,
    le_smul_of_forall_gt hc fun d hd' ↦ (hd d hd').2⟩

section Convergence

variable {ι : Type*} {l : Filter ι} {T : ι → 𝓓^{n}(Ω, F) →L[ℝ] ℝ} {μ : Measure Ω}
  {B : ι → E → F ≃L[ℝ] F}
  (hB' : ∀ i, ContDiffOn ℝ n (fun x ↦ (B i x).symm.toContinuousLinearMap) Ω)
  (hcomp : ∀ K : Set E, IsCompact K → K ⊆ (Ω : Set E) →
    ∃ c : ι → ℝ≥0, Tendsto c l (𝓝 1) ∧ ∀ᶠ i in l,
      ∀ x ∈ K, ∀ v, ‖B i x v‖ ≤ (c i : ℝ) * ‖v‖ ∧ ‖v‖ ≤ (c i : ℝ) * ‖B i x v‖)
  (hconv : ∀ f : C_c(Ω, ℝ),
    Tendsto (fun i ↦ ∫ x, f x ∂massMeasure (T i)) l (𝓝 (∫ x, f x ∂μ)))

include hcomp hconv in
private theorem tendsto_integral_massMeasureWithComass_of_tendsto_massMeasure_nonneg
    [FiniteDimensional ℝ E] (f : C_c(Ω, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun i ↦ ∫ x, f x ∂massMeasureWithComass (B i) (hB' i) (T i)) l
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
        (∫ x, f x ∂massMeasureWithComass (B i) (hB' i) (T i)) ∧
      (∫ x, f x ∂massMeasureWithComass (B i) (hB' i) (T i)) ≤
        (c i : ℝ) * (∫ x, f x ∂massMeasure (T i)) := by
    filter_upwards [hcmp, hc.eventually (lt_mem_nhds zero_lt_one)] with i hi hci
    let ν := massMeasureWithComass (B i) (hB' i) (T i)
    have hν : IsFiniteMeasureOnCompacts ν := by
      change IsFiniteMeasureOnCompacts (massMeasure (transportComass (B i) (hB' i) (T i)))
      infer_instance
    have hcmp' := restrict_massMeasureWithComass_compare (T i) (B i) (hB' i)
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
theorem tendsto_integral_massMeasureWithComass_of_tendsto_massMeasure
    (f : C_c(Ω, ℝ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂massMeasureWithComass (B i) (hB' i) (T i)) l
      (𝓝 (∫ x, f x ∂μ)) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simpa only [massMeasureWithComass, massMeasure_eq_zero_of_not_finiteDimensional hE]
      using hconv f
  let p := f ⊔ 0
  let q := (-f) ⊔ 0
  have hp (x : Ω) : 0 ≤ p x := by simp [p]
  have hq (x : Ω) : 0 ≤ q x := by simp [q]
  have heq (ν : Measure Ω) [IsFiniteMeasureOnCompacts ν] :
      (∫ x, p x ∂ν) - (∫ x, q x ∂ν) = ∫ x, f x ∂ν := by
    have hpν : Integrable (fun x ↦ p x) ν :=
      p.continuous.integrable_of_hasCompactSupport p.hasCompactSupport
    have hqν : Integrable (fun x ↦ q x) ν :=
      q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport
    rw [← integral_sub hpν hqν]
    apply integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change max (f x) 0 - max (-f x) 0 = f x
    exact max_zero_sub_max_neg_zero_eq_self _
  have hfin (i : ι) : IsFiniteMeasureOnCompacts (massMeasureWithComass (B i) (hB' i) (T i)) := by
    change IsFiniteMeasureOnCompacts (massMeasure (transportComass (B i) (hB' i) (T i)))
    infer_instance
  have h1 := (tendsto_integral_massMeasureWithComass_of_tendsto_massMeasure_nonneg
    hB' hcomp hconv p hp).sub (hconv p)
  have h2 := (tendsto_integral_massMeasureWithComass_of_tendsto_massMeasure_nonneg
    hB' hcomp hconv q hq).sub (hconv q)
  have hdiff : Tendsto (fun i ↦ (∫ x, f x ∂massMeasureWithComass (B i) (hB' i) (T i)) -
      (∫ x, f x ∂massMeasure (T i))) l (𝓝 0) := by
    have h := h1.sub h2
    simp only [sub_self] at h
    convert h using 1
    ext i
    rw [← heq (massMeasureWithComass (B i) (hB' i) (T i)), ← heq (massMeasure (T i))]
    ring
  simpa only [sub_add_cancel, zero_add] using hdiff.add (hconv f)

end Convergence

end Distribution
