/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.SmoothClosure
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Smooth representatives of all-order Sobolev chart readings

A smooth function on a compact chart closure has every Sobolev order. Conversely,
on a patch smoothly equivalent to a convex patch, Sobolev membership at every order
gives a single representative smooth on the closure.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

namespace TauCeti.Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {g : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem eventually_norm_iteratedFDeriv_le_of_contDiffOn_closure
    (hg : ContDiffOn ℝ ∞ g (closure (Ω : Set E))) {x : E}
    (hx : x ∈ closure (Ω : Set E)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω → ‖iteratedFDeriv ℝ j g y‖ ≤ C := by
  obtain ⟨S, hS, p, hp⟩ := contDiffWithinAt_nat.1 (contDiffWithinAt_infty.1 (hg x hx) j)
  rw [insert_eq_of_mem hx] at hS
  have hxS := mem_of_mem_nhdsWithin hx hS
  obtain ⟨U, hU, hxU, hUS⟩ := mem_nhdsWithin.1 hS
  have hnorm : ContinuousWithinAt (fun y ↦ ‖p y j‖) S x :=
    (hp.cont j le_rfl x hxS).norm
  have hnear : {y | ‖p y j‖ < ‖p x j‖ + 1} ∈ 𝓝[S] x :=
    hnorm (gt_mem_nhds (lt_add_one _))
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.1 hnear
  refine ⟨‖p x j‖ + 1, by positivity, ?_⟩
  filter_upwards [hU.mem_nhds hxU, hV.mem_nhds hxV] with y hyU hyV hy
  have hsub : U ∩ (Ω : Set E) ⊆ S := fun z hz ↦ hUS ⟨hz.1, subset_closure hz.2⟩
  have hdiff := (hU.inter Ω.isOpen).uniqueDiffOn (𝕜 := ℝ)
  have heq := (hp.mono hsub).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hdiff ⟨hyU, hy⟩
  have hgy : ContDiffAt ℝ j g y :=
    ((hg.mono subset_closure).contDiffAt (Ω.isOpen.mem_nhds hy)).of_le (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hdiff hgy ⟨hyU, hy⟩] at heq
  rw [← heq]
  exact (hVS ⟨hyV, hsub ⟨hyU, hy⟩⟩).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_bound_norm_iteratedFDeriv_of_contDiffOn_closure
    (hΩc : IsCompact (closure (Ω : Set E)))
    (hg : ContDiffOn ℝ ∞ g (closure (Ω : Set E))) (j : ℕ) :
    ∃ C : ℝ, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ j g y‖ ≤ C := by
  classical
  choose C hC hnear using fun x : closure (Ω : Set E) ↦
    eventually_norm_iteratedFDeriv_le_of_contDiffOn_closure hg x.property j
  obtain ⟨s, hs⟩ := hΩc.elim_nhds_subcover'
    (fun x hx ↦ {y | y ∈ Ω → ‖iteratedFDeriv ℝ j g y‖ ≤ C ⟨x, hx⟩})
    (fun x hx ↦ hnear ⟨x, hx⟩)
  refine ⟨∑ x ∈ s, C x, fun y hy ↦ ?_⟩
  obtain ⟨x, hxy⟩ := mem_iUnion.1 (hs (subset_closure hy))
  obtain ⟨hx, hxy⟩ := mem_iUnion.1 hxy
  exact (hxy hy).trans (Finset.single_le_sum (fun z _ ↦ hC z) hx)

/-- A function smooth on a compact chart closure represents an element of every
Sobolev space on the open chart domain. -/
theorem exists_value_ae_eq_of_contDiffOn_closure (hΩc : IsCompact (closure (Ω : Set E)))
    (hg : ContDiffOn ℝ ∞ g (closure (Ω : Set E))) (k : ℕ) :
    ∃ w : Wkp volume Ω 2 k, Wkp.value k w =ᵐ[volume.restrict (Ω : Set E)] g := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2
      ((measure_mono subset_closure).trans_lt hΩc.measure_lt_top).ne
  refine exists_value_ae_eq_of_contDiffOn k ((hg.of_le (by simp)).mono subset_closure) ?_
  intro j _
  obtain ⟨C, hC⟩ := exists_bound_norm_iteratedFDeriv_of_contDiffOn_closure hΩc hg j
  have hjcont : ContinuousOn (iteratedFDeriv ℝ j g) (Ω : Set E) :=
    ContinuousOn.continuousOn_iteratedFDeriv (hg.mono subset_closure) Ω.isOpen (by simp)
  refine MemLp.of_bound (hjcont.aestronglyMeasurable Ω.isOpen.measurableSet) C ?_
  exact (ae_restrict_mem Ω.isOpen.measurableSet).mono hC

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem det_fderiv_homeomorph_ne_zero (e : E ≃ₜ E)
    (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm) (x : E) :
    (fderiv ℝ e x).det ≠ 0 := by
  have hcomp : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x (he'.differentiable (by simp)).differentiableAt
      (he.differentiable (by simp)).differentiableAt]
    simp only [e.symm_comp_self, fderiv_id]
  intro hz
  change LinearMap.det (fderiv ℝ e x).toLinearMap = 0 at hz
  have h := congrArg ContinuousLinearMap.det hcomp
  change LinearMap.det (_ ∘ₗ _) = LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) at h
  rw [LinearMap.det_comp, hz, mul_zero, LinearMap.det_id] at h
  exact zero_ne_one h

/-- Membership in every finite-order Sobolev space yields a single smooth representative
on a compact chart closure whenever the patch is smoothly deformed from a convex patch.
This applies to interior balls and to smooth straightenings of half-balls. -/
theorem exists_contDiffOn_closure_ae_eq_of_forall_wkp_of_smooth_chart
    (hΩc : IsCompact (closure (Ω : Set E))) (e : E ≃ₜ E)
    (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm)
    (hconv : Convex ℝ (e ⁻¹' (Ω : Set E))) {u : E → ℝ}
    (hu : ∀ k, ∃ w : Wkp volume Ω 2 k, Wkp.value k w =ᵐ[volume.restrict (Ω : Set E)] u) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (closure (Ω : Set E)) ∧
      u =ᵐ[volume.restrict (Ω : Set E)] g := by
  let P : Opens E := ⟨e ⁻¹' (Ω : Set E), Ω.isOpen.preimage e.continuous⟩
  have heP : MapsTo e P Ω := fun _ hx ↦ hx
  have hsP : MapsTo e.symm Ω P := fun y hy ↦ by
    change e (e.symm y) ∈ Ω
    rwa [e.apply_symm_apply]
  have hPsub : (P : Set E) ⊆ e.symm '' closure (Ω : Set E) :=
    fun x hx ↦ ⟨e x, subset_closure (heP hx), e.symm_apply_apply x⟩
  have hPc := (hΩc.image e.symm.continuous).of_isClosed_subset isClosed_closure
    (closure_minimal hPsub (hΩc.image e.symm.continuous).isClosed)
  have hU (k : ℕ) : ∃ w : Wkp volume P 2 k,
      Wkp.value k w =ᵐ[volume.restrict (P : Set E)] (u ∘ e) := by
    obtain ⟨w, hw⟩ := hu k
    obtain ⟨L, c, heₖ⟩ := Wkp.IsChangeOfVariables.exists_of_isCompact_closure (k := k)
      isOpen_univ he.contDiffOn (by simp) (by simp) e.injective.injOn
      (fun x _ ↦ det_fderiv_homeomorph_ne_zero e he he' x) hPc (subset_univ _) heP
    exact ⟨Wkp.compL heₖ w, (Wkp.value_compL_ae heₖ w).trans (heₖ.ae_comp hw)⟩
  obtain ⟨g, hg, hgu⟩ := hconv.exists_contDiffOn_closure_ae_eq_of_forall_wkp hU
  obtain ⟨L, c, hs₁⟩ := Wkp.IsChangeOfVariables.exists_of_isCompact_closure (k := 1)
    isOpen_univ he'.contDiffOn (by simp) (by simp) e.symm.injective.injOn
    (fun x _ ↦ det_fderiv_homeomorph_ne_zero e.symm he' he x) hΩc (subset_univ _) hsP
  refine ⟨g ∘ e.symm, hg.comp he'.contDiffOn (hsP.closure e.symm.continuous), ?_⟩
  filter_upwards [hs₁.ae_comp hgu] with x hx
  simpa only [Function.comp_apply, e.apply_symm_apply] using hx

end TauCeti.Wkp
