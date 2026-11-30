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
open scoped ContDiff

namespace TauCeti.Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- A function smooth on a compact chart closure represents an element of every
Sobolev space on the open chart domain. -/
theorem exists_value_ae_eq_of_contDiffOn_closure (hΩc : IsCompact (closure (Ω : Set E)))
    (hΩdiff : UniqueDiffOn ℝ (closure (Ω : Set E))) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g (closure (Ω : Set E))) (k : ℕ) :
    ∃ w : Wkp volume Ω 2 k, Wkp.value k w =ᵐ[volume.restrict (Ω : Set E)] g := by
  refine exists_value_ae_eq_of_contDiffOn k ((hg.of_le (by simp)).mono subset_closure) ?_
  intro j _
  have hcont := hg.continuousOn_iteratedFDerivWithin (m := j) (by simp) hΩdiff
  have hmem : MemLp (iteratedFDerivWithin ℝ j g (closure (Ω : Set E))) 2
      (volume.restrict (Ω : Set E)) :=
    hcont.memLp_restrict_of_subset_isCompact hΩc Ω.isOpen.measurableSet subset_closure 2
  refine MemLp.ae_eq ?_ hmem
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact iteratedFDerivWithin_eq_iteratedFDeriv hΩdiff
    ((hg.contDiffAt (mem_of_superset (Ω.isOpen.mem_nhds hx) subset_closure)).of_le (by simp))
    (subset_closure hx)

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
