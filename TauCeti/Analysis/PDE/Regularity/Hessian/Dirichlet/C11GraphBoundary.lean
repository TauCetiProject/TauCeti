/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence
public import TauCeti.Analysis.InnerProductSpace.GraphPatch
import TauCeti.Analysis.Calculus.IteratedGradient.Trace
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry

/-!
# The `W^{2,p}` Dirichlet problem on Euclidean domains with `C^{1,1}` graph boundary

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary (`Set.HasC11GraphBoundary`):
near each boundary point `Ω` is the region above the graph of a differentiable function, with
bounded Lipschitz derivative, over a hyperplane. This file transports two results of the `W^{2,p}`
theory on domains in `ℝ × E` to `Ω`:

* **The Laplacian is onto** (in the `TauCeti` namespace,
  `exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary`).
  For `1 < p < ∞`, `Δ` maps `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` onto `Lᵖ(Ω)`: Gilbarg–Trudinger's
  Theorem 9.15 with `A = I`
  (`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).
* **Uniqueness for strong solutions**
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_hasC11GraphBoundary`).
  For `n + 1 ≤ p < ∞`, if `A` is positive definite and `c ≤ 0` almost everywhere, a solution
  `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `tr (A ∘ D²u) + c u = 0` vanishes: the weak maximum principle
  for strong solutions on Lipschitz domains
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero`).

## The argument

A set with `C^{1,1}` graph boundary has boundary charts onto `ℝ × ℝⁿ` in which it lies above the
graph of a function with Lipschitz derivative
(`Set.HasC11GraphBoundary.exists_chart_of_mem_frontier`). A fixed linear isometry `g` of
`ℝ^{n+1}` onto `ℝ × ℝⁿ` (`TauCeti.euclideanSpaceIsometryWithLpProd`) carries `Ω` onto a domain
`g Ω` with `C^{1,1}` boundary in the sense of the `W^{2,p}` theory for continuous coefficients
(`TauCeti.exists_affineIsometryEquiv_of_mem_frontier_preimage`), and `u ↦ u ∘ g⁻¹` identifies the
Sobolev spaces of the two domains (`TauCeti.Wkp.compLinearIsometryEquiv`). The trace
`tr (A ∘ D²u)` transforms by conjugating `A` by `g`
(`LinearIsometryEquiv.trace_comp_iteratedGradientCongr_symm_one`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 9.15.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Module
open scoped ENNReal NNReal

namespace TauCeti

open Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

local notation "G" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-- The image `g Ω` of `Ω ⊆ ℝ^{n+1}` under the isometry `g = euclideanSpaceIsometryWithLpProd`
onto `ℝ × ℝⁿ`. -/
private def modelDomain (Omega : Opens E) : Opens G :=
  ⟨(euclideanSpaceIsometryWithLpProd (n := n) finrank_euclideanSpace_fin).symm ⁻¹' Omega,
    Omega.isOpen.preimage
      (euclideanSpaceIsometryWithLpProd (n := n) finrank_euclideanSpace_fin).symm.continuous⟩

private theorem coe_eq_preimage_modelDomain (Omega : Opens E) :
    (Omega : Set E) = euclideanSpaceIsometryWithLpProd (n := n) finrank_euclideanSpace_fin ⁻¹'
      (modelDomain Omega) := by
  ext x
  simp [modelDomain]

private theorem isBounded_modelDomain {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E)) :
    Bornology.IsBounded (modelDomain Omega : Set G) :=
  (euclideanSpaceIsometryWithLpProd (n := n) finrank_euclideanSpace_fin).symm.antilipschitzWith
    |>.isBounded_preimage hΩ

/-- The `C^{1,1}` graph charts of `Ω`, composed with `g⁻¹`, are boundary charts of `g Ω` in the form
of the `W^{2,p}` theory for continuous coefficients. -/
private theorem exists_chart_of_mem_frontier_modelDomain {Omega : Opens E}
    (hbdry : (Omega : Set E).HasC11GraphBoundary) :
    ∀ y ∈ frontier (modelDomain Omega : Set G),
      ∃ (e : G ≃ᵃⁱ[ℝ] G) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (h₀ r₀ : ℝ),
        e y = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ modelDomain Omega ↔ φ z.snd < z.fst) := by
  intro y hy
  refine exists_affineIsometryEquiv_of_mem_frontier_preimage
    (euclideanSpaceIsometryWithLpProd (n := n) finrank_euclideanSpace_fin) (fun x hx => ?_) hy
  obtain ⟨e, φ, h₀, r₀, K, hey, hh₀, hr₀, hφ0, hφ, hK, hgraph⟩ :=
    hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hx
  exact ⟨e, φ, h₀, r₀, hey, hh₀, hr₀, hφ0, hφ, hK.locallyLipschitz, hgraph⟩

/-- **The Laplacian is onto.** On a bounded open set `Ω ⊆ ℝ^{n+1}` with `C^{1,1}` graph boundary
and for `1 < p < ∞`, every `f ∈ Lᵖ(Ω)` is `Δu` for some `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`:
Gilbarg–Trudinger's Theorem 9.15 on `g Ω`, transported back along `g`. -/
theorem exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary)
    (f : Lp ℝ p ((volume : Measure E).restrict Omega)) :
    ∃ u : Wkp (volume : Measure E) Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        LinearMap.trace ℝ E (iteratedGradient 1 u x) = f x := by
  set g := euclideanSpaceIsometryWithLpProd (n := n) finrank_euclideanSpace_fin
  have hΩΩ' := coe_eq_preimage_modelDomain Omega
  have hg : MeasurePreserving g volume volume := g.measurePreserving
  have hg' : MeasurePreserving g.symm (volume.restrict (modelDomain Omega : Set G))
      (volume.restrict (Omega : Set E)) :=
    g.symm.measurePreserving.restrict_preimage Omega.isOpen.measurableSet
  have hgr : MeasurePreserving g (volume.restrict (Omega : Set E))
      (volume.restrict (modelDomain Omega : Set G)) := by
    rw [hΩΩ']
    exact hg.restrict_preimage (modelDomain Omega).isOpen.measurableSet
  -- The solution of `Δw = f ∘ g⁻¹` on `g Ω`.
  obtain ⟨w, ⟨hw0, hw⟩, -⟩ :=
    existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq hp hp_top
      (isBounded_modelDomain hΩ) (exists_chart_of_mem_frontier_modelDomain hbdry)
      (A := fun _ => ContinuousLinearMap.id ℝ G) (fun _ _ => continuousWithinAt_const)
      (fun _ _ => ⟨1, one_pos, fun ξ => by simp⟩)
      (b := 0) (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
      (c := 0) (γ := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
      (ae_of_all _ fun _ => le_rfl) (Lp.compMeasurePreserving g.symm hg' f)
  -- Transport `w` back to `Ω` along `g`.
  refine ⟨compLinearIsometryEquiv hg hΩΩ' 2 w,
    firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule hg hΩΩ' hw0, ?_⟩
  filter_upwards [iteratedGradient_compLinearIsometryEquiv_ae hg hΩΩ' 1 w,
    hgr.quasiMeasurePreserving.ae hw,
    hgr.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hg')] with x h₁ h₂ h₃
  simp only [ContinuousLinearMap.id_comp, Pi.zero_apply, inner_zero_left, add_zero, zero_mul,
    traceCLM_apply] at h₂
  rw [h₁, LinearIsometryEquiv.trace_iteratedGradientCongr_symm_one, h₂, h₃, Function.comp_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- **Uniqueness for strong solutions.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}`
graph boundary and let `n + 1 ≤ p < ∞`. If `A(x)` is positive definite and `c(x) ≤ 0` for almost
every `x ∈ Ω`, a solution `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `tr (A ∘ D²u) + c u = 0` vanishes: the
weak maximum principle for strong solutions on the Lipschitz domain `g Ω`, transported back. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_hasC11GraphBoundary
    (hp_top : p ≠ ⊤) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E}
    (hA : ∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ)
    {c : E → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set E), c x ≤ 0)
    {u : Wkp (volume : Measure E) Omega p 2} (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = 0) :
    u = 0 := by
  set g := euclideanSpaceIsometryWithLpProd (n := n) finrank_euclideanSpace_fin
  have hgs : MeasurePreserving g.symm volume volume := g.symm.measurePreserving
  have hΩ'Ω : (modelDomain Omega : Set G) = g.symm ⁻¹' Omega := rfl
  have hg' : MeasurePreserving g.symm (volume.restrict (modelDomain Omega : Set G))
      (volume.restrict (Omega : Set E)) :=
    hgs.restrict_preimage Omega.isOpen.measurableSet
  set T := compLinearIsometryEquiv (p := p) hgs hΩ'Ω 2
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv
    (isBounded_modelDomain hΩ) (exists_chart_of_mem_frontier_modelDomain hbdry)
  have hpn' : (finrank ℝ G : ℝ≥0∞) ≤ p := by
    rwa [finrank_withLp_real_prod, finrank_euclideanSpace_fin]
  -- On `g Ω`, `u ∘ g⁻¹` solves the equation with the conjugated coefficient `g A g⁻¹`.
  refine T.map_eq_zero_iff.1 (eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero hp_top hpn'
    hL (isBounded_modelDomain hΩ)
    (A := fun y => (g : E →L[ℝ] G) ∘L A (g.symm y) ∘L (g.symm : G →L[ℝ] E)) ?_
    (c := fun y => c (g.symm y)) (hg'.quasiMeasurePreserving.ae hc)
    (firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule hgs hΩ'Ω hu0) ?_)
  · filter_upwards [hg'.quasiMeasurePreserving.ae hA] with y hy ξ hξ
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'']
    rw [LinearIsometryEquiv.inner_map_eq_flip]
    exact hy (g.symm ξ) fun h => hξ (by simpa using congrArg g h)
  · filter_upwards [iteratedGradient_compLinearIsometryEquiv_ae hgs hΩ'Ω 1 u,
      value_compLinearIsometryEquiv_ae hgs hΩ'Ω 2 u, hg'.quasiMeasurePreserving.ae heq]
      with y h₁ h₂ h₃
    have hB : (g.symm : G →L[ℝ] E) ∘L ((g : E →L[ℝ] G) ∘L A (g.symm y) ∘L
        (g.symm : G →L[ℝ] E)) ∘L (g.symm.symm : E →L[ℝ] G) = A (g.symm y) := by
      ext v
      simp
    rw [h₁, h₂, traceCLM_apply, LinearIsometryEquiv.trace_comp_iteratedGradientCongr_symm_one,
      hB, ← traceCLM_apply]
    exact h₃

end TauCeti
