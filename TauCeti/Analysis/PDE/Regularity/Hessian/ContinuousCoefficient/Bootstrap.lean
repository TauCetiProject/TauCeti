/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Regularity
public import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.Wkp.Embedding
public import TauCeti.Analysis.Sobolev.Wkp.Exponent
public import TauCeti.Analysis.Sobolev.Wkp.Gluing
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Interior Sobolev regularity for strong solutions

For continuous, elliptic principal coefficients, a strong solution gains integrability
locally up to the exponent of the forcing. Interior Sobolev embedding provides the
integrability of the value and first derivative needed at each step of the gain. Compact
gluing gives native Sobolev representatives on relatively compact open subdomains.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
variable {Ω : Opens E} {a : E → E →L[ℝ] E} {f : E → ℝ}
variable {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]

private theorem exists_wkp_ball_of_inv_sub_inv_le
    (hp : 1 < p) (hq : 1 < q) (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹)
    (ha : ContinuousOn a Ω) (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure E) Ω (p : ℝ≥0∞) 2)
    (hf : MemLpLoc (q : ℝ≥0∞) (Ω : Set E) f volume)
    (heq : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 u x)) = f x)
    {x : E} (hx : x ∈ Ω) :
    ∃ V : Opens E, x ∈ V ∧ V ≤ Ω ∧
      ∃ v : Wkp (volume : Measure E) V (q : ℝ≥0∞) 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : E → E →L[ℝ] E) =ᵐ[volume.restrict V]
          Wkp.iteratedGradient 1 u := by
  obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  let U : Opens E := ⟨ball x r, isOpen_ball⟩
  have hUΩ : U ≤ Ω := ball_subset_closedBall.trans hrΩ
  have hUc : IsCompact (closure (U : Set E)) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hUcl : closure (U : Set E) ⊆ Ω := closure_ball_subset_closedBall.trans hrΩ
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_inv_sub_inv_le (μ := volume)
    hpq hgap hUc hUcl
  obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_succ_of_ae_eq hUΩ S hS 0
  let w := Wkp.restrictL hUΩ 2 u
  have hw : (Wkp.value 2 w : E → ℝ) =ᵐ[volume.restrict U] Wkp.value 2 u :=
    Wkp.value_restrictL_ae hUΩ 2 u
  have hH : (Wkp.iteratedGradient 1 w : E → E →L[ℝ] E) =ᵐ[volume.restrict U]
      Wkp.iteratedGradient 1 u := Wkp.iteratedGradient_restrictL_ae hUΩ 1 u
  have hG : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : E → E) =ᵐ[volume.restrict U]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    change ⇑(Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (Wkp.restrictL hUΩ 2 u))) =ᵐ[_] _
    rw [Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae hUΩ 0 (Wkp.lowerOrder 1 u)
  have huq := (Lp.memLp (Wkp.value 1 (T u))).ae_eq ((hT u).1.trans hw.symm)
  have hgq := (Lp.memLp (Wkp.iteratedGradient 0 (T u))).ae_eq ((hT u).2.trans hG.symm)
  have hwEq : ∀ᵐ y ∂volume.restrict U,
      LinearMap.trace ℝ E ((a y).comp (Wkp.iteratedGradient 1 w y)) = f y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUΩ heq, hH] with y hy hHy
    rwa [hHy]
  obtain ⟨ρ, hρ, hBU, v, hv, hvH⟩ :=
    exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn
      (by exact_mod_cast hp) ENNReal.coe_ne_top (by exact_mod_cast hq) ENNReal.coe_ne_top
      (ha.mono hUΩ) (fun y hy ↦ hell y (hUΩ hy)) w
      (hf.memLp_restrict_of_isCompact_closure hUc hUcl) huq hgq hwEq (mem_ball_self hr)
  exact ⟨⟨ball x ρ, isOpen_ball⟩, mem_ball_self hρ, hBU.trans hUΩ, v,
    hv.trans (ae_restrict_of_ae_restrict_of_subset hBU hw),
    hvH.trans (ae_restrict_of_ae_restrict_of_subset hBU hH)⟩

private theorem exists_wkp_ball_of_inv_sub_inv_le_mul
    (j : ℕ) (hp : 1 < p) (hq : 1 < q) (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ j * (finrank ℝ E : ℝ)⁻¹)
    (ha : ContinuousOn a Ω) (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure E) Ω (p : ℝ≥0∞) 2)
    (hf : MemLpLoc (q : ℝ≥0∞) (Ω : Set E) f volume)
    (heq : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 u x)) = f x)
    {x : E} (hx : x ∈ Ω) :
    ∃ V : Opens E, x ∈ V ∧ V ≤ Ω ∧
      ∃ v : Wkp (volume : Measure E) V (q : ℝ≥0∞) 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : E → E →L[ℝ] E) =ᵐ[volume.restrict V]
          Wkp.iteratedGradient 1 u := by
  induction j generalizing q with
  | zero =>
    have hgap₀ : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ 0 := by
      simpa only [Nat.cast_zero, zero_mul] using hgap
    exact exists_wkp_ball_of_inv_sub_inv_le hp hq hpq (hgap₀.trans (by positivity))
      ha hell u hf heq hx
  | succ j ih =>
    by_cases hstep : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹
    · exact exists_wkp_ball_of_inv_sub_inv_le hp hq hpq hstep ha hell u hf heq hx
    let d : ℝ := (finrank ℝ E : ℝ)⁻¹
    have hpp : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
    have hqq : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hsum : 0 < (q : ℝ)⁻¹ + d := add_pos_of_pos_of_nonneg (inv_pos.mpr hqq) hd
    let s : ℝ≥0 := ⟨((q : ℝ)⁻¹ + d)⁻¹, (inv_pos.mpr hsum).le⟩
    have hss : 0 < (s : ℝ) := inv_pos.mpr hsum
    have hs_inv : (s : ℝ)⁻¹ = (q : ℝ)⁻¹ + d := inv_inv _
    have hps : p ≤ s := by
      exact_mod_cast (inv_le_inv₀ hss hpp).1 (by rw [hs_inv]; linarith)
    have hsq : s ≤ q := by
      exact_mod_cast (inv_le_inv₀ hqq hss).1 (by rw [hs_inv]; linarith)
    have hs : 1 < s := hp.trans_le hps
    have : Fact (1 ≤ (s : ℝ≥0∞)) := ⟨by exact_mod_cast hs.le⟩
    have hgap' : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ ≤ j * d := by
      rw [hs_inv]
      rw [Nat.cast_succ] at hgap
      change (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (j + 1) * d at hgap
      linarith only [hgap]
    obtain ⟨V, hxV, hVΩ, v, hv, hvH⟩ :=
      ih hs hps hgap' (hf.mono_exponent (by exact_mod_cast hsq))
    have hvEq : ∀ᵐ y ∂volume.restrict V,
        LinearMap.trace ℝ E ((a y).comp (Wkp.iteratedGradient 1 v y)) = f y := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hVΩ heq, hvH] with y hy hHy
      rwa [hHy]
    obtain ⟨W, hxW, hWV, w, hw, hwH⟩ :=
      exists_wkp_ball_of_inv_sub_inv_le hs hq hsq (by rw [hs_inv]; change _ ≤ d; linarith)
        (ha.mono hVΩ) (fun y hy ↦ hell y (hVΩ hy)) v (hf.mono_set hVΩ) hvEq hxV
    exact ⟨W, hxW, hWV.trans hVΩ, w,
      hw.trans (ae_restrict_of_ae_restrict_of_subset hWV hv),
      hwH.trans (ae_restrict_of_ae_restrict_of_subset hWV hvH)⟩

/-- A strong solution of a pointwise elliptic equation with continuous principal coefficients
and locally `L^q` data belongs to `W^{2,q}` on every relatively compact open subdomain. The weak
Hessian on the subdomain agrees almost everywhere with the original weak Hessian. -/
theorem exists_wkp_of_trace_comp_iteratedGradient_eq_of_continuousOn
    (hp : 1 < p)
    (ha : ContinuousOn a Ω) (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure E) Ω (p : ℝ≥0∞) 2)
    (hf : MemLpLoc (q : ℝ≥0∞) (Ω : Set E) f volume)
    (heq : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 u x)) = f x)
    {U : Opens E} (hUc : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Ω) :
    ∃ v : Wkp (volume : Measure E) U (q : ℝ≥0∞) 2,
      (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict U] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : E → E →L[ℝ] E) =ᵐ[volume.restrict U]
        Wkp.iteratedGradient 1 u := by
  have hsub : U ≤ Ω := subset_closure.trans hUΩ
  by_cases hNT : Nontrivial E
  swap
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hNT
    obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_closure (mu := volume)
      (p := (q : ℝ≥0∞)) hUc 2 (g := fun _ ↦ Wkp.value 2 u 0) contDiffOn_const
    have hv' : (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict U] Wkp.value 2 u :=
      hv.trans (.of_forall fun x ↦ congrArg (Wkp.value 2 u) (Subsingleton.elim 0 x))
    exact ⟨v, hv', .of_forall fun _ ↦ Subsingleton.elim _ _⟩
  by_cases hpq : p ≤ q
  · have hq := hp.trans_le hpq
    have hd : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
    have hp₀ : (1 : ℝ) < p := by exact_mod_cast hp
    have hq₀ : (0 : ℝ) ≤ q := NNReal.coe_nonneg q
    have hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ) * (finrank ℝ E : ℝ)⁻¹ := by
      rw [mul_inv_cancel₀ hd.ne']
      have h := inv_anti₀ (a := (p : ℝ)) zero_lt_one hp₀.le
      rw [inv_one] at h
      linarith [inv_nonneg.mpr hq₀]
    obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_of_isCompact hUc subset_closure 2
      (Omega := U) (u := (Wkp.value 2 u : E → ℝ)) fun x hx ↦ by
        obtain ⟨V, hxV, -, v, hv, -⟩ :=
          exists_wkp_ball_of_inv_sub_inv_le_mul (finrank ℝ E) hp hq hpq hgap ha hell u hf heq
            (hUΩ hx)
        refine ⟨V, hxV, Wkp.restrictL inf_le_right 2 v, ?_⟩
        exact (Wkp.value_restrictL_ae inf_le_right 2 v).trans
          (ae_restrict_of_ae_restrict_of_subset inf_le_right hv)
    exact ⟨v, hv, (Wkp.iteratedGradient_restrictL_ae le_rfl 1 v).symm.trans
      (Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq le_rfl hsub 1 hv)⟩
  · have : IsFiniteMeasure (volume.restrict (U : Set E)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hUc.measure_lt_top
    have hqp : (q : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast le_of_not_ge hpq
    let w := Wkp.restrictL hsub 2 u
    exact ⟨Wkp.ofExponentLEL hqp 2 w,
      (Wkp.value_ofExponentLEL_ae hqp 2 w).trans (Wkp.value_restrictL_ae hsub 2 u),
      (Wkp.iteratedGradient_ofExponentLEL_ae hqp 1 w).trans
        (Wkp.iteratedGradient_restrictL_ae hsub 1 u)⟩

/-- A local `W^{2,2}` strong solution of a continuous elliptic equation has a
`W^{2,q}` representative on every relatively compact open subdomain when the forcing is
locally in `L^q`. -/
theorem strongSolution_interiorW2pUpgrade
    (ha : ContinuousOn a Ω) (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (hf : MemLpLoc (q : ℝ≥0∞) (Ω : Set E) f volume)
    {u : E → ℝ}
    (hu : ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧ V ≤ Ω ∧
      ∃ v : Wkp (volume : Measure E) V 2 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict V] u ∧
        ∀ᵐ y ∂volume.restrict V,
          LinearMap.trace ℝ E ((a y).comp (Wkp.iteratedGradient 1 v y)) = f y)
    {U : Opens E} (hUc : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Ω) :
    ∃ v : Wkp (volume : Measure E) U (q : ℝ≥0∞) 2,
      (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict U] u := by
  have htwo : (Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞))) := ⟨by norm_num⟩
  refine Wkp.exists_value_ae_eq_of_isCompact hUc subset_closure 2 fun x hx ↦ ?_
  obtain ⟨V, hxV, hVΩ, v, hv, hvEq⟩ := hu x (hUΩ hx)
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (V.isOpen.mem_nhds hxV)
  let B : Opens E := ⟨ball x r, isOpen_ball⟩
  have hBc : IsCompact (closure (B : Set E)) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hBV : closure (B : Set E) ⊆ V := closure_ball_subset_closedBall.trans hrV
  obtain ⟨w, hw, -⟩ := exists_wkp_of_trace_comp_iteratedGradient_eq_of_continuousOn
    (p := 2) (by norm_num) (ha.mono hVΩ) (fun y hy ↦ hell y (hVΩ hy))
    (by simpa only [ENNReal.coe_ofNat] using v) (hf.mono_set hVΩ)
    (by simpa only [ENNReal.coe_ofNat, id_eq] using hvEq) hBc hBV
  refine ⟨B, mem_ball_self hr, Wkp.restrictL inf_le_right 2 w, ?_⟩
  exact (Wkp.value_restrictL_ae inf_le_right 2 w).trans
    (ae_restrict_of_ae_restrict_of_subset inf_le_right
      (hw.trans (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hBV) hv)))

end TauCeti
