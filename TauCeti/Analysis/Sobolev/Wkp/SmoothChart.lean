/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.SmoothClosure

/-!
# Smooth representatives of all-order L² Sobolev chart readings

On a patch smoothly equivalent to a convex patch, membership in `W^{k,2}` for every `k`
gives a single representative smooth on the closure.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

namespace TauCeti.Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

/-- Membership in every L² Sobolev space `W^{k,2}(Ω)` yields a single smooth representative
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
  -- Membership in `P` is definitionally membership in the preimage defining this open set.
  have heP : MapsTo e P Ω := fun _ hx ↦ hx
  have hsP : MapsTo e.symm Ω P := fun y hy ↦ by
    -- Unfold the local open set `P` so the inverse identity can rewrite its membership goal.
    change e (e.symm y) ∈ Ω
    rwa [e.apply_symm_apply]
  have hPsub : (P : Set E) ⊆ e.symm '' closure (Ω : Set E) :=
    fun x hx ↦ ⟨e x, subset_closure (heP hx), e.symm_apply_apply x⟩
  have hPc := (hΩc.image e.symm.continuous).of_isClosed_subset isClosed_closure
    (closure_minimal hPsub (hΩc.image e.symm.continuous).isClosed)
  have hU (k : ℕ) : ∃ w : Wkp volume P 2 k,
      Wkp.value k w =ᵐ[volume.restrict (P : Set E)] (u ∘ e) := by
    obtain ⟨w, hw⟩ := hu k
    obtain ⟨L, c, heₖ⟩ := Wkp.IsChangeOfVariables.exists_of_contDiff_homeomorph (k := k)
      he (he'.differentiable (by simp)) (by simp) (by simp) hPc heP
    exact ⟨Wkp.compL heₖ w, (Wkp.value_compL_ae heₖ w).trans (heₖ.ae_comp hw)⟩
  -- The carrier of `P` is definitionally `e ⁻¹' Ω`, so `hconv` applies to this open set.
  obtain ⟨g, hg, hgu⟩ := hconv.exists_contDiffOn_closure_ae_eq_of_forall_wkp hU
  obtain ⟨L, c, hs₁⟩ := Wkp.IsChangeOfVariables.exists_of_contDiff_homeomorph (k := 1)
    he' (he.differentiable (by simp)) (by simp) (by simp) hΩc hsP
  refine ⟨g ∘ e.symm, hg.comp he'.contDiffOn (hsP.closure e.symm.continuous), ?_⟩
  filter_upwards [hs₁.ae_comp hgu] with x hx
  simpa only [Function.comp_apply, e.apply_symm_apply] using hx

end TauCeti.Wkp
