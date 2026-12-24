/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.VariationMeasure
public import TauCeti.Analysis.Distribution.Mass.Measure
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Mass and total variation from a divergence pairing

For a map on test forms that pairs oriented volume-form contractions with the integral of the
divergence against a scalar weight, its mass is the test-field supremum defining
`TauCeti.totalVariationOn`. For a locally integrable weight on the ambient open set,
this supremum measures the variation of its distributional derivative. If a linear map has such a
pairing with a weight that is not locally integrable, the map is zero.
-/

public noncomputable section

open ContinuousAlternatingMap Distribution MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions ENNReal Topology

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1))) {Ω : Opens E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- Every test form of codimension one is the contraction of the oriented volume form by a test
vector field with the same pointwise norm. -/
private theorem exists_postcompCLM_curryLeft_eq (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) :
    ∃ φ : 𝓓(Ω, E), postcompCLM o.volumeFormL.curryLeft φ = ω ∧ ∀ x, ‖φ x‖ = ‖ω x‖ := by
  let e := o.volumeFormContractionLinearIsometryEquiv
  refine ⟨postcompCLM e.symm.toContinuousLinearEquiv.toContinuousLinearMap ω, ?_, fun x ↦ ?_⟩
  · ext x : 1
    exact (o.volumeFormContractionLinearIsometryEquiv_apply _).symm.trans (e.apply_symm_apply (ω x))
  · simp

section Function

variable (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) → ℝ) {μ : Measure E} {u : E → ℝ}
  (hT : ∀ φ : 𝓓(Ω, E), T (postcompCLM o.volumeFormL.curryLeft φ) =
    ∫ x, divergenceCLM φ x * u x ∂μ)

include hT

/-- The mass of a map on test forms whose value on contractions of the oriented volume form is the
divergence pairing with a scalar weight equals the supremum defining `totalVariationOn`. For a
weight locally integrable on the ambient open set, this is its distributional variation there. -/
theorem mass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul :
    mass T = TauCeti.totalVariationOn μ Ω u := by
  refine le_antisymm (mass_le_iff.2 fun ω hω ↦ ?_)
    (TauCeti.totalVariationOn_le_iff.2 fun φ hφ ↦ ?_)
  · obtain ⟨φ, rfl, hφ⟩ := o.exists_postcompCLM_curryLeft_eq ω
    rw [hT, Real.eNorm_eq_ofReal_abs]
    exact TauCeti.ofReal_abs_integral_le_totalVariationOn φ fun x ↦ (hφ x).trans_le (hω x)
  · rw [← hT]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
      ((Real.eNorm_eq_ofReal_abs _).symm.trans_le (enorm_le_mass fun x ↦ ?_))
    simpa using (o.norm_volumeFormL_curryLeft (φ x)).trans_le (hφ x)

/-- On an open subdomain, the local mass of a divergence pairing is the total variation
of its scalar weight on that subdomain. -/
theorem localMass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul
    {W : Opens E} (hW : W ≤ Ω) : localMass T W = TauCeti.totalVariationOn μ W u := by
  rw [← mass_comp_monoCLM (f := T) hW]
  refine o.mass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul _ fun φ ↦ ?_
  rw [Function.comp_apply, ← postcompCLM_monoCLM, hT]
  simp only [divergenceCLM_monoCLM hW φ]

/-- A divergence pairing has locally finite mass exactly when its weight has finite total
variation on an open neighborhood of every compact subset of the ambient domain. -/
theorem hasLocallyFiniteMass_iff_of_apply_curryLeft_eq_integral_divergenceCLM_mul :
    HasLocallyFiniteMass T ↔
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.totalVariationOn μ U u ≠ ∞ := by
  constructor
  · intro hfin K hK hKΩ
    obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK Ω.isOpen hKΩ
    obtain ⟨C, -, hC⟩ := hfin.exists_nonneg_bound hL hLΩ
    refine ⟨⟨interior L, isOpen_interior⟩, hKL, ?_⟩
    rw [← o.localMass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul
      T hT (interior_subset.trans hLΩ)]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C * 1)) (localMass_le_iff.2 ?_)
    intro ω hωL hω
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC ω (hωL.trans interior_subset) 1 hω)
  · refine fun hfin ↦ hasLocallyFiniteMass_def.2 fun K hK hKΩ ↦ ?_
    obtain ⟨U, hKU, hUfin⟩ := hfin K hK hKΩ
    have hWfin : TauCeti.totalVariationOn μ (Ω ⊓ U) u ≠ ∞ :=
      ne_top_of_le_ne_top hUfin (TauCeti.totalVariationOn_mono inf_le_right)
    refine ⟨(TauCeti.totalVariationOn μ (Ω ⊓ U) u).toReal, ENNReal.toReal_nonneg, fun ω hω ↦ ?_⟩
    -- Contract by a field on `Ω ⊓ U`, whose norm is at most that of the test form.
    obtain ⟨ω, rfl⟩ := exists_monoCLM_eq_of_tsupport_subset ℝ (inf_le_left : Ω ⊓ U ≤ Ω)
      (hω.trans (subset_inter hKΩ hKU))
    obtain ⟨φ, rfl, hφ⟩ := o.exists_postcompCLM_curryLeft_eq ω
    set c := ‖(monoCLM ℝ (postcompCLM o.volumeFormL.curryLeft φ) :
      𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)).toBoundedContinuousFunction‖
    have hφc (x : E) : ‖φ x‖ ≤ c := by
      have h := BoundedContinuousFunction.norm_coe_le_norm
        (monoCLM ℝ (postcompCLM o.volumeFormL.curryLeft φ) :
          𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ)).toBoundedContinuousFunction x
      rwa [TestFunction.coe_toBoundedContinuousFunction, coe_monoCLM_of_le le_rfl inf_le_left,
        ← hφ x] at h
    have h := TauCeti.ofReal_abs_integral_le_ofReal_mul_totalVariationOn (μ := μ) (u := u) φ hφc
    rw [← postcompCLM_monoCLM, hT, Real.norm_eq_abs, mul_comm]
    simp only [divergenceCLM_monoCLM inf_le_left φ]
    rwa [← ENNReal.ofReal_toReal hWfin, ← ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

end Function

section Linear

variable [BorelSpace E]

omit [Fact (finrank ℝ E = k + 1)] [MeasurableSpace E] [BorelSpace E] in
/-- Near each point of an open set, some test vector field has divergence equal to the
dimension. -/
private theorem exists_divergenceCLM_eventuallyEq_finrank {x : E} (hx : x ∈ Ω) :
    ∃ φ : 𝓓(Ω, E), divergenceCLM φ =ᶠ[𝓝 x] fun _ ↦ (finrank ℝ E : ℝ) := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq.trans_subset hrΩ⟩
  let φ : 𝓓(Ω, E) := TauCeti.smulTestField (Ω := Ω) (b := id) contDiffOn_id ψ
  have hφ : ⇑φ =ᶠ[𝓝 x] id := χ.eventuallyEq_one.mono fun y hy ↦ by
    have hy' : ψ y = 1 := hy
    simp [φ, hy']
  refine ⟨φ, (hφ.fderiv (𝕜 := ℝ)).mono fun y hy ↦ ?_⟩
  rw [divergenceCLM_apply, hy, fderiv_id]
  exact LinearMap.trace_id ℝ E

variable {𝓕 : Type*} [FunLike 𝓕 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) ℝ]
  [LinearMapClass 𝓕 ℝ 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) ℝ]
  (T : 𝓕) {μ : Measure E} {u : E → ℝ}
  (hT : ∀ φ : 𝓓(Ω, E), T (postcompCLM o.volumeFormL.curryLeft φ) =
    ∫ x, divergenceCLM φ x * u x ∂μ)

include hT

/-- A linear map given by the divergence pairing with a weight that is not locally integrable is
zero. Some field pairs with the weight through a nonintegrable product; adding it to a field with
integrable product gives another nonintegrable product, so by linearity both pairings vanish. -/
private theorem coe_eq_zero_of_not_locallyIntegrableOn (hu : ¬LocallyIntegrableOn u Ω μ) :
    ⇑T = 0 := by
  obtain ⟨x, hx, hxu⟩ : ∃ x ∈ Ω, ¬IntegrableAtFilter u (𝓝[(Ω : Set E)] x) μ := by
    simpa only [LocallyIntegrableOn, not_forall, exists_prop, SetLike.mem_coe] using hu
  obtain ⟨φ₁, hφ₁⟩ := exists_divergenceCLM_eventuallyEq_finrank hx
  have h₁ : ¬Integrable (fun y ↦ divergenceCLM φ₁ y * u y) μ := by
    intro h
    obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.mp hφ₁
    refine hxu ⟨s, mem_nhdsWithin_of_mem_nhds (hso.mem_nhds hxs), ?_⟩
    have hd : (finrank ℝ E : ℝ) ≠ 0 := by
      rw [(Fact.out : finrank ℝ E = k + 1)]
      positivity
    exact (integrable_const_mul_iff hd.isUnit u).mp
      (h.integrableOn.congr_fun (fun y hy ↦ by simp only [hs y hy]) hso.measurableSet)
  funext ω
  obtain ⟨φ, rfl, -⟩ := o.exists_postcompCLM_curryLeft_eq ω
  by_cases h : Integrable (fun y ↦ divergenceCLM φ y * u y) μ
  · have h₂ : ¬Integrable (fun y ↦ divergenceCLM (φ + φ₁) y * u y) μ := fun h' ↦ h₁ <| by
      simpa only [map_add, _root_.add_apply, add_mul, Pi.sub_def, add_sub_cancel_left] using
        h'.sub h
    have h₃ := hT (φ + φ₁)
    rwa [map_add, map_add, hT φ₁, integral_undef h₁, integral_undef h₂, add_zero] at h₃
  · rw [hT, integral_undef h, Pi.zero_apply]

/-- The mass measure of a linear map given by a divergence pairing is the variation measure of the
weight. If the weight is not locally integrable, both are zero. -/
theorem massMeasure_eq_variationMeasure_of_apply_curryLeft_eq_integral_divergenceCLM_mul :
    massMeasure T = TauCeti.variationMeasure μ Ω u := by
  by_cases hu : LocallyIntegrableOn u Ω μ
  swap
  · have hT₀ := o.coe_eq_zero_of_not_locallyIntegrableOn T hT hu
    rw [TauCeti.variationMeasure_eq_zero_of_not (fun h ↦ hu h.1)]
    exact (massMeasure_eq_zero_iff (hT₀ ▸ hasLocallyFiniteMass_zero)).2 hT₀
  have hfin := o.hasLocallyFiniteMass_iff_of_apply_curryLeft_eq_integral_divergenceCLM_mul T hT
  by_cases h : HasLocallyFiniteMass T
  · refine TauCeti.eq_variationMeasure hu (hfin.mp h) fun W hW ↦ ?_
    rw [massMeasure_preimage_coe h W.isOpen,
      o.localMass_eq_totalVariationOn_of_apply_curryLeft_eq_integral_divergenceCLM_mul T hT hW]
  · rw [massMeasure_of_not_hasLocallyFiniteMass h,
      TauCeti.variationMeasure_eq_zero_of_not (fun h' ↦ h (hfin.mpr h'.2))]

end Linear

end Orientation
