/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.VariableComass.Measure.Comparison
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Smul

/-!
# Vague mass convergence under vanishing comass distortion

When the factors comparing the varying comass to the reference norm tend to one, vague
convergence of the reference mass measures implies vague convergence of the varying comass
mass measures.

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
    simpa only [p, q, CompactlySupportedContinuousMap.toReal_apply,
      CompactlySupportedContinuousMap.nnrealPart_apply, CompactlySupportedContinuousMap.neg_apply,
      CompactlySupportedContinuousMap.coe_toContinuousMap] using
      (integral_eq_integral_pos_part_sub_integral_neg_part
        (f.continuous.integrable_of_hasCompactSupport (μ := ν) f.hasCompactSupport)).symm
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
