/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence
import TauCeti.Analysis.Calculus.IteratedGradient.Trace
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.Regularity.Hessian.Sobolev
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry

/-!
# The `W^{2,p}` Dirichlet problem for coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary (`Set.HasC11GraphBoundary`):
near each boundary point `Ω` is the region above the graph of a differentiable function, with
bounded Lipschitz derivative, over a hyperplane. Let `A` be a field of endomorphisms of `ℝ^{n+1}`
of vanishing mean oscillation, neither symmetric nor continuous in general, bounded on `ℝ^{n+1}`
and uniformly elliptic on an open set containing `closure Ω`, and let `c` be bounded, measurable
and `c ≤ 0`. For exponents `p > 2` with `p ≥ n + 1`, this file proves Chiarenza–Frasca–Longo's
theorem (Trans. Amer. Math. Soc. 336 (1993), Theorem 4.4) for

`L u = tr (A ∘ D²u) + c u`:

* **The estimate**
  (`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO`). There is
  `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving `L u = f` almost everywhere on `Ω`
  satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`.
* **Solvability**
  (`TauCeti.PDE.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_mul_eq_of_memVMO`).
  For every `f ∈ Lᵖ(Ω)` the Dirichlet problem `L u = f` in `Ω`, `u = 0` on `∂Ω`, has exactly one
  strong solution `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`.

These are the counterparts, for coefficients of vanishing mean oscillation, of Gilbarg–Trudinger's
Lemma 9.17 and Theorem 9.15 for continuous coefficients
(`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq` and
`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).

The restriction on the exponent comes from uniqueness. The a priori estimate with the `Lᵖ` norm of
`u` on the right holds for every `p > 2`
(`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), and removing that norm
needs the injectivity of `L` on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. For `p ≥ n + 1` this is the weak
maximum principle for strong solutions, since `W^{2,p}(Ω)` then embeds in `C(closure Ω)`. For
`2 < p < n + 1` it would need the regularity of strong solutions up to the boundary for VMO
coefficients, the counterpart of Gilbarg–Trudinger's Lemma 9.16, which lifts a solution in
`W^{2,p}(Ω)` to `W^{2,q}(Ω)` for every `q > p`; this file does not prove it. The operator has no
drift term, as in Chiarenza–Frasca–Longo's theorem: the weak maximum principle with a drift `b`
(`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero`) asks for `p > n + 1`
and for the integrability of `|b|^{n+1} / det S`, `S` the symmetric part of `A`.

## The argument

* **Charts.** A set with `C^{1,1}` graph boundary has boundary charts onto `ℝ × ℝⁿ` in which it
  lies above the graph of a function with Lipschitz derivative
  (`Set.HasC11GraphBoundary.exists_chart_of_mem_frontier`). A fixed linear isometry `g` of
  `ℝ^{n+1}` onto `ℝ × ℝⁿ` carries `Ω` onto a domain `g Ω` with `C^{1,1}` boundary in the sense of
  the `W^{2,p}` theory for continuous coefficients, and `u ↦ u ∘ g⁻¹` identifies the Sobolev spaces
  of the two domains (`TauCeti.Wkp.compLinearIsometryEquiv`). The trace `tr (A ∘ D²u)` transforms
  by conjugating `A` by `g` (`LinearIsometryEquiv.trace_comp_iteratedGradientCongr_symm_one`).
* **The Laplacian.** Gilbarg–Trudinger's Theorem 9.15 on `g Ω`, with `A = I`, transported back,
  makes `Δ` map `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` onto `Lᵖ(Ω)`.
* **Uniqueness.** The weak maximum principle for strong solutions on the Lipschitz domain `g Ω`
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero`), transported back, makes
  `L` injective on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` when `p ≥ n + 1`. It needs only the positive
  definiteness of `A` and `c ≤ 0`.
* **The estimate.** `‖u‖ ≤ D (‖L u‖ + ‖u‖_{Lᵖ})` for VMO coefficients, the compactness of
  `W^{2,p}(Ω) → Lᵖ(Ω)` on the Lipschitz domain `Ω` and the injectivity of `L` bound `L` below on
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` (Peetre's argument,
  `TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`).
* **The method of continuity.** Along the segment `Lₜ = (1 - t) Δ + t L`, `t ∈ [0, 1]`, the
  coefficients `(1 - t) I + t A` have vanishing mean oscillation and are uniformly elliptic with
  the constant `min 1 λ`, and `t c ≤ 0`, so each `Lₜ` is bounded below. Compactness of `[0, 1]`
  makes the bound uniform (`IsCompact.exists_forall_norm_le_mul_norm_apply`), and the method of
  continuity (`IsPreconnected.surjective_iff_of_forall_norm_le`) carries the surjectivity of `Δ`
  to `L`.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity), Theorem 9.15 and Lemma 9.17.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Module
open scoped ENNReal NNReal

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

local notation "G" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-! ### Transport to the model space `ℝ × ℝⁿ` -/

private theorem finrank_model (n : ℕ) :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) = n + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).finrank_eq, finrank_prod,
    finrank_self, finrank_euclideanSpace_fin, add_comm]

/-- A linear isometry of `ℝ^{n+1}` onto `ℝ × ℝⁿ`, the model space of the boundary charts of the
`W^{2,p}` theory for continuous coefficients. -/
private def modelIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))).reindex
    (finCongr (finrank_model n))).repr).symm

/-- The image `g Ω` of `Ω ⊆ ℝ^{n+1}` under `modelIsometry`. -/
private def modelDomain (Omega : Opens E) : Opens G :=
  ⟨(modelIsometry n).symm ⁻¹' Omega, Omega.isOpen.preimage (modelIsometry n).symm.continuous⟩

private theorem coe_eq_preimage_modelDomain (Omega : Opens E) :
    (Omega : Set E) = modelIsometry n ⁻¹' (modelDomain Omega) := by
  ext x
  simp [modelDomain]

private theorem isBounded_modelDomain {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E)) :
    Bornology.IsBounded (modelDomain Omega : Set G) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hΩ
  exact isBounded_iff_forall_norm_le.2 ⟨R, fun y hy => by
    simpa using hR ((modelIsometry n).symm y) hy⟩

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
  set g := modelIsometry n
  have hy' : g.symm y ∈ frontier (Omega : Set E) := by
    have h := g.symm.toHomeomorph.preimage_frontier (Omega : Set E)
    rw [LinearIsometryEquiv.coe_toHomeomorph] at h
    rw [← mem_preimage, h]
    exact hy
  obtain ⟨e, φ, h₀, r₀, K, hey, hh₀, hr₀, hφ0, hφ, hK, hgraph⟩ :=
    hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hy'
  refine ⟨g.symm.toAffineIsometryEquiv.trans e, φ, h₀, r₀, hey, hh₀, hr₀, hφ0, hφ,
    hK.locallyLipschitz, fun z hz => ?_⟩
  rw [← hgraph z hz]
  exact iff_of_eq (congrArg (· ∈ Omega) (g.symm.toAffineIsometryEquiv.apply_symm_apply _))

/-- **The Laplacian is onto.** On a bounded open set `Ω ⊆ ℝ^{n+1}` with `C^{1,1}` graph boundary
and for `1 < p < ∞`, every `f ∈ Lᵖ(Ω)` is `Δu` for some `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`:
Gilbarg–Trudinger's Theorem 9.15 on `g Ω`, transported back along `g`. -/
private theorem exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq (hp : 1 < p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary)
    (f : Lp ℝ p ((volume : Measure E).restrict Omega)) :
    ∃ u : Wkp (volume : Measure E) Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        LinearMap.trace ℝ E (iteratedGradient 1 u x) = f x := by
  set g := modelIsometry n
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
private theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_hasC11GraphBoundary
    (hp_top : p ≠ ⊤) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E}
    (hA : ∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ)
    {c : E → ℝ} (hc : ∀ᵐ x ∂volume.restrict (Omega : Set E), c x ≤ 0)
    {u : Wkp (volume : Measure E) Omega p 2} (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c x * value 2 u x = 0) :
    u = 0 := by
  set g := modelIsometry n
  have hgs : MeasurePreserving g.symm volume volume := g.symm.measurePreserving
  have hΩ'Ω : (modelDomain Omega : Set G) = g.symm ⁻¹' Omega := rfl
  have hg' : MeasurePreserving g.symm (volume.restrict (modelDomain Omega : Set G))
      (volume.restrict (Omega : Set E)) :=
    hgs.restrict_preimage Omega.isOpen.measurableSet
  set T := compLinearIsometryEquiv (p := p) hgs hΩ'Ω 2
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv
    (isBounded_modelDomain hΩ) (exists_chart_of_mem_frontier_modelDomain hbdry)
  have hpn' : (finrank ℝ G : ℝ≥0∞) ≤ p := by rwa [finrank_model]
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

/-! ### The estimate and solvability -/

/-- A bounded operator `T` realizing `u ↦ tr (A ∘ D²u) + c u` turns the equation almost everywhere
into the equation `T u = f` in `Lᵖ(Ω)`. -/
private theorem eq_iff_ae_traceCLM_comp_add_mul_eq {Omega : Opens E} {A : E → E →L[ℝ] E}
    {c₀ : E → ℝ}
    {T : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega)}
    (hT : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x)
    (u : Wkp (volume : Measure E) Omega p 2) (f : Lp ℝ p ((volume : Measure E).restrict Omega)) :
    T u = f ↔ ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x :=
  ⟨fun h => by
    filter_upwards [hT u] with x hx
    rw [← hx, h],
  fun h => Lp.ext (by
    filter_upwards [hT u, h] with x h₁ h₂
    rw [h₁, h₂])⟩

/-- The estimate of Gilbarg–Trudinger's Lemma 9.17 for VMO coefficients, for any bounded operator
`T` realizing `u ↦ tr (A ∘ D²u) + c u` on `W^{2,p}(Ω)`. -/
private theorem exists_norm_le_mul_norm_of_memVMO (hp : 2 < p) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p)
    (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    {T : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega)}
    (hT : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x) :
    ∃ C : ℝ, ∀ u, firstOrder 1 u ∈ w1p0Submodule volume Omega p → ‖u‖ ≤ C * ‖T u‖ := by
  -- The estimate with the `Lᵖ` norm of `u` on the right.
  obtain ⟨D, hD⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry hA
    hAΛ hW hΩW hlam hell (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ
  -- `Ω` is a Lipschitz domain, so `W^{2,p}(Ω) → Lᵖ(Ω)` is compact.
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hK := isCompactOperator_valueL_of_isCompactOperator_lowerOrderL
    (isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
      (W1p.isCompactOperator_valueL_of_isLipschitzDomain (mu := volume) (p := p) hL hΩ) 1)
  -- Peetre's argument, with the injectivity of `T` from the maximum principle.
  obtain ⟨k, hk, hkb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator hK T
    (fun u hu0 => hD u (T u) hu0 ((hT u).mono fun x hx => by simp [hx]))
    (fun u hu0 hTu =>
      eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_hasC11GraphBoundary hp_top hpn
        hΩ hbdry (A := A) (by
          filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx ξ hξ
          exact (mul_pos hlam (by positivity)).trans_le (hell x (hΩW (subset_closure hx)) ξ))
        hc0 hu0 (by
          filter_upwards [(eq_iff_ae_traceCLM_comp_add_mul_eq hT u 0).1 hTu,
            Lp.coeFn_zero ℝ p ((volume : Measure E).restrict Omega)] with x h₁ h₂
          exact h₁.trans h₂))
  refine ⟨k⁻¹, fun u hu0 => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hk]
  linarith [hkb u hu0]

/-- The estimate along the segment from the Laplacian to `L u = tr (A ∘ D²u) + c u`: if `T₀` and
`T₁` realize the two operators on `W^{2,p}(Ω)`, then for each `t ∈ [0, 1]` the operator
`(1 - t) T₀ + t T₁`, which realizes the operator with coefficients `(1 - t) I + t A` and `t c`, is
bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. These coefficients have vanishing mean oscillation
and satisfy the hypotheses with the constants `1 + Λ`, `min 1 λ` and `κ`. -/
private theorem exists_norm_le_mul_norm_lineMap_of_memVMO (hp : 2 < p)
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    {T₀ T₁ : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega)}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ u, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖ := by
  refine exists_norm_le_mul_norm_of_memVMO hp hpn hp_top hΩ hbdry
    (A := fun y => (1 - t) • ContinuousLinearMap.id ℝ E + t • A y)
    (((memVMO_const ((1 - t) • ContinuousLinearMap.id ℝ E)).add (hA.const_smul t)).congr_ae
      (Filter.Eventually.of_forall fun _ => rfl))
    (Λ := 1 + Λ) (fun y => ?_) hW hΩW (lam := min 1 lam) (lt_min one_pos hlam) (fun y hy ξ => ?_)
    (c₀ := fun x => t * c₀ x) (κ := κ) (hc.const_mul t)
    (hcκ.mono fun x hx => by
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [abs_nonneg (c₀ x), ht.2])
    (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx) fun u => ?_
  · -- `‖(1 - t) I + t A y‖ ≤ (1 - t) + t Λ ≤ 1 + Λ`.
    have h₁ : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖(1 - t) • ContinuousLinearMap.id ℝ E + t • A y‖
        ≤ (1 - t) * ‖ContinuousLinearMap.id ℝ E‖ + t * ‖A y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
            Real.norm_of_nonneg ht.1]
      _ ≤ ((1 + Λ : ℝ≥0) : ℝ) := by
          push_cast
          nlinarith [hAΛ y, ht.1, ht.2, NNReal.coe_nonneg Λ, norm_nonneg (A y)]
  · -- Ellipticity with the constant `min 1 λ`, a convex combination of those of `I` and `A`.
    have hm₁ : min 1 lam * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
    have hm₂ : min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hell y hy ξ)
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [mul_le_mul_of_nonneg_left hm₁ (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left hm₂ ht.1]
  · -- `(1 - t) T₀ + t T₁` realizes the operator with these coefficients.
    rw [AffineMap.lineMap_apply_module]
    filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_add ((1 - t) • T₀ u) (t • T₁ u),
      Lp.coeFn_smul (1 - t) (T₀ u), Lp.coeFn_smul t (T₁ u)] with x h₀ h₁ hadd hs₀ hs₁
    simp only [add_apply, smul_apply, hadd, Pi.add_apply, hs₀, hs₁, Pi.smul_apply, h₀, h₁,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
      map_add, map_smul, traceCLM_apply, smul_eq_mul]
    ring

/-- **The `W^{2,p}` estimate for the Dirichlet problem with VMO coefficients**
(Chiarenza–Frasca–Longo, Theorem 4.4). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}`
graph boundary (`Set.HasC11GraphBoundary`) and let `2 < p < ∞` with `n + 1 ≤ p`. Let `A` be a
field of endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, neither symmetric nor continuous
in general, bounded by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ > 0` on an open set `W`
containing the closure of `Ω`, and let `c` be measurable with `|c| ≤ κ` and `c ≤ 0` almost
everywhere on `Ω`. Then there is `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies
`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. This is the VMO counterpart of Gilbarg–Trudinger's Lemma 9.17,
`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO (hp : 2 < p)
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp (volume : Measure E) Omega p 2)
      (f : Lp ℝ p ((volume : Measure E).restrict Omega)),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ
  have hT' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x :=
    fun u => (hT u).mono fun x hx => by simpa using hx
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_of_memVMO hp hpn hp_top hΩ hbdry hA hAΛ hW hΩW hlam
    hell hc hcκ hc0 hT'
  exact ⟨C, fun u f hu0 heq => (eq_iff_ae_traceCLM_comp_add_mul_eq hT' u f).2 heq ▸ hC u hu0⟩

/-- **The Dirichlet problem in `W^{2,p}` for VMO coefficients** (Chiarenza–Frasca–Longo,
Theorem 4.4). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`) and let `2 < p < ∞` with `n + 1 ≤ p`. Let `A` be a field of
endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, neither symmetric nor continuous in
general, bounded by `Λ` on `ℝ^{n+1}` and elliptic with constant `λ > 0` on an open set `W`
containing the closure of `Ω`, and let `c` be measurable with `|c| ≤ κ` and `c ≤ 0` almost
everywhere on `Ω`. Then for every `f ∈ Lᵖ(Ω)` there is exactly one
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with `tr (A ∘ D²u) + c u = f` almost everywhere on `Ω`. Its norm is
bounded by `TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO`.
This is the VMO counterpart of Gilbarg–Trudinger's Theorem 9.15,
`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`. -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_mul_eq_of_memVMO
    (hp : 2 < p) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    (f : Lp ℝ p ((volume : Measure E).restrict Omega)) :
    ∃! u : Wkp (volume : Measure E) Omega p 2,
      firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x := by
  have hp1 : 1 < p := ENNReal.one_lt_two.trans hp
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, hT₀⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) (A := fun _ => ContinuousLinearMap.id ℝ E) (Λ := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le)
    (b := 0) (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
    (c := 0) (γ := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ
  have hT₀' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x) :=
    fun u => (hT₀ u).mono fun x hx => by simpa [traceCLM_apply] using hx
  have hT₁' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x :=
    fun u => (hT₁ u).mono fun x hx => by simpa using hx
  -- The Banach space `M = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and the segment `t ↦ (1 - t) T₀ + t T₁` on it.
  set M : Submodule ℝ (Wkp (volume : Measure E) Omega p 2) :=
    (w1p0Submodule volume Omega p).toSubmodule.comap (firstOrderL 1).toLinearMap
  have hM : ∀ u, u ∈ M ↔ firstOrder 1 u ∈ w1p0Submodule volume Omega p := fun u => by
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, firstOrderL_apply,
      ClosedSubmodule.mem_toSubmodule_iff]
  have : CompleteSpace M :=
    ((w1p0Submodule volume Omega p).isClosed.preimage (firstOrderL 1).continuous).completeSpace_coe
  set T : ℝ → M →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega) :=
    fun t => (AffineMap.lineMap T₀ T₁ t).comp M.subtypeL
  have hTc : Continuous T := AffineMap.lineMap_continuous.clm_comp continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hTc.continuousOn
    fun t ht => by
      obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_lineMap_of_memVMO hp hpn hp_top hΩ hbdry hA hAΛ hW
        hΩW hlam hell hc hcκ hc0 hT₀' hT₁' ht
      exact ⟨C, fun u => hC u ((hM u).1 u.property)⟩
  -- The Laplacian is onto, and by the method of continuity so is `L`.
  have hsurj₀ : Function.Surjective (T 0) := fun g => by
    obtain ⟨u, hu0, hu⟩ :=
      exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq hp1 hp_top hΩ hbdry g
    refine ⟨⟨u, (hM u).2 hu0⟩, Lp.ext ?_⟩
    filter_upwards [hT₀' u, hu] with x h₁ h₂
    simp only [T, AffineMap.lineMap_apply_zero, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    rw [h₁, h₂]
  obtain ⟨u, hu⟩ := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hTc.continuousOn hC
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1 hsurj₀ f
  have hTu : T₁ u = f := by simpa [T] using hu
  refine ⟨u, ⟨(hM u).1 u.property, (eq_iff_ae_traceCLM_comp_add_mul_eq hT₁' u f).1 hTu⟩,
    fun v ⟨hv0, hv⟩ => ?_⟩
  -- Uniqueness: `v - u ∈ M` and `T₁ (v - u) = 0`.
  have hTv : T₁ v = f := (eq_iff_ae_traceCLM_comp_add_mul_eq hT₁' v f).2 hv
  have h := hC 1 (right_mem_Icc.2 zero_le_one) ⟨v - u, M.sub_mem ((hM v).2 hv0) u.property⟩
  simp only [T, AffineMap.lineMap_apply_one, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_sub, hTv, hTu, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (Subtype.ext_iff.1 (norm_le_zero_iff.1 h))

end PDE

end TauCeti
