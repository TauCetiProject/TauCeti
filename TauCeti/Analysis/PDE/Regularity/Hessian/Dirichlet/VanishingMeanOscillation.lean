/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence
import TauCeti.Analysis.Calculus.IteratedGradient.Trace
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The `W^{2,p}` Dirichlet problem for coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have principal coefficients `A` that are bounded and of vanishing mean oscillation on `ℝ^{n+1}` and
uniformly elliptic on a neighbourhood of `closure Ω`, neither symmetric nor continuous in general,
and lower-order coefficients `b`, `c` that are bounded and measurable with `c ≤ 0`. For an exponent
`p` with `2 < p < ∞` and `n + 1 < p`, this file proves:

* **The a priori estimate** (in the `TauCeti.PDE` namespace,
  `exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO`): every
  `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` satisfies `‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}`.
* **Unique solvability** (in the `TauCeti.PDE` namespace,
  `existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO`):
  for every `f ∈ Lᵖ(Ω)` the problem `L u = f` almost everywhere in `Ω`, `u ∈ W^{1,p}_0(Ω)`, has
  exactly one solution `u ∈ W^{2,p}(Ω)`.

These are Chiarenza–Frasca–Longo's Theorem 4.4 in the range `p > max 2 (n + 1)`, for nonsymmetric
coefficients with lower-order terms; for continuous `A` they are Gilbarg–Trudinger's Lemma 9.17 and
Theorem 9.15 (`TauCeti.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq`,
`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).

## The argument

* **Uniqueness.** For `p > n + 1`, Morrey's embedding makes a solution `u` of `L u = 0` continuous
  on `closure Ω` and `C¹` in `Ω`, vanishing on `∂Ω`, and the Aleksandrov–Bakelman–Pucci maximum
  principle with a drift
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero`) gives `u = 0`.
  It needs only that `Ω` is a Lipschitz domain.
  It applies since `det ((A + A†) / 2) ≥ λ^{n+1}`
  (`ContinuousLinearMap.pow_finrank_le_det_two_inv_smul_add_adjoint`), so that `|b|^{n+1} / det`
  is bounded. Neither continuity nor vanishing mean oscillation of `A` is used here.
* **The a priori estimate.** The global estimate `‖u‖ ≤ C (‖L u‖ + ‖u‖_{Lᵖ})`
  (`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), Rellich–Kondrachov on the
  Lipschitz domain `Ω` and uniqueness remove `‖u‖_{Lᵖ}` by Peetre's argument
  (`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`).
* **The Laplacian.** A linear isometry `g` of `ℝ^{n+1}` onto `ℝ × ℝⁿ`
  (`TauCeti.prodEuclideanIsometry`) carries `Ω` to an open set
  whose boundary charts (`Set.HasC11GraphBoundary.exists_chart_of_mem_frontier`) are those of the
  `W^{2,p}` theory for continuous coefficients, where `Δ` is onto; transporting back along `g`
  keeps the trace of the Hessian.
* **The method of continuity.** Along `L_t = (1 - t) Δ + t L`, `t ∈ [0, 1]`, the coefficients
  `(1 - t) I + t A`, `t b`, `t c` are of the same kind, so each `L_t` is bounded below on
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, and the surjectivity of `Δ` passes to `L`
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`).

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity), Theorem 9.15 and Lemma 9.17.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter Module
open scoped ENNReal NNReal

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The Dirichlet problem for the Laplacian in `W^{2,p}`.** On a bounded open set `Ω ⊆ ℝ^{n+1}`
with `C^{1,1}` graph boundary, for `1 < p < ∞` every `f ∈ Lᵖ(Ω)` is `tr D²u = Δu` for some
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. This is
`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq` for
`A = I`, `b = 0`, `c = 0`, read on an isometric copy of `Ω` in `ℝ × ℝⁿ`. -/
theorem exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E} (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) (f : Lp ℝ p (volume.restrict (Omega : Set E))) :
    ∃ u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        LinearMap.trace ℝ E (iteratedGradient 1 u x) = f x := by
  set g : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (prodEuclideanIsometry (by rw [finrank_euclideanSpace_fin])).symm
  set Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :=
    ⟨g.symm ⁻¹' Omega, Omega.isOpen.preimage g.symm.continuous⟩
  have hΩΩ' : (Omega : Set E) = g ⁻¹' Ω' := by
    ext x
    simp [Ω']
  have hg : MeasurePreserving g volume volume := g.measurePreserving
  have hg' : MeasurePreserving g.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Omega : Set E)) :=
    g.symm.measurePreserving.restrict_preimage Omega.isOpen.measurableSet
  have hgr : MeasurePreserving g (volume.restrict (Omega : Set E))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))))) := by
    rw [hΩΩ']
    exact hg.restrict_preimage Ω'.isOpen.measurableSet
  have hΩ' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) := by
    have h := g.lipschitzWith.isBounded_image hΩ
    rwa [LinearIsometryEquiv.image_eq_preimage_symm] at h
  -- The solution `u'` of `Δu' = f ∘ g⁻¹` on `Ω'`, from the theory for continuous coefficients.
  obtain ⟨u', ⟨hu'0, hu'⟩, -⟩ :=
    existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq hp hp_top
      hΩ' (fun y hy => exists_affineIsometryEquiv_of_mem_frontier_preimage (g := g.symm)
        (fun x hx => by
          obtain ⟨e, γ, h₀, r₀, K, hex, hh₀, hr₀, hγ0, hγ, hK, hmem⟩ :=
            hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hx
          exact ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hK.locallyLipschitz, hmem⟩) hy)
      (A := fun _ => ContinuousLinearMap.id ℝ _) (fun _ _ => continuousWithinAt_const)
      (fun _ _ => ⟨1, one_pos, fun ξ => by simp⟩) (b := 0) (β := 0) aestronglyMeasurable_const
      (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0) aestronglyMeasurable_const
      (ae_of_all _ fun _ => by simp) (ae_of_all _ fun _ => le_rfl)
      (Lp.compMeasurePreserving g.symm hg' f)
  -- Transport `u'` back to `Ω` along `g`.
  refine ⟨compLinearIsometryEquiv hg hΩΩ' 2 u',
    firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule hg hΩΩ' hu'0, ?_⟩
  filter_upwards [iteratedGradient_compLinearIsometryEquiv_ae hg hΩΩ' 1 u',
    hgr.quasiMeasurePreserving.ae hu',
    hgr.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hg')] with x h₁ h₂ h₃
  rw [h₃, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at h₂
  rw [h₁, LinearIsometryEquiv.trace_iteratedGradientCongr_symm_one]
  simpa using h₂

/-- **Uniqueness for the Dirichlet problem with measurable coefficients.** On a bounded open set
`Ω ⊆ ℝ^{n+1}` that is a Lipschitz domain, for instance one with Lipschitz graph boundary
(`Set.HasLipschitzGraphBoundary.isLipschitzDomain`), let `n + 1 < p < ∞`, let `A` be elliptic with
constant `λ > 0` on `Ω`, with no regularity in `x`, and let `b` be bounded and `c ≤ 0`. A
solution `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = 0` vanishes. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_isLipschitzDomain
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E))
    (hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n))) {A : E → E →L[ℝ] E}
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ (Omega : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ}
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) {u : Wkp volume Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = 0) :
    u = 0 := by
  -- An isometric copy of `Ω` in the model space `ℝ × ℝⁿ` is a Lipschitz domain.
  set g : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (prodEuclideanIsometry (by rw [finrank_euclideanSpace_fin])).symm
  obtain ⟨L, hLg⟩ : ∃ L, (g '' (Omega : Set E)).IsLipschitzDomainWith L := by
    refine IsLipschitzDomain.exists_isLipschitzDomainWith (by
      simpa using hL.image g.toAffineIsometryEquiv) ?_
    rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_frontier]
    exact hΩ.isCompact_frontier.image g.continuous
  have hpos : ∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ ξ, ξ ≠ 0 → 0 < ⟪A x ξ, ξ⟫_ℝ := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx ξ hξ
    exact (mul_pos hlam (by positivity)).trans_le (hell x hx ξ)
  -- `|b|^{n+1} / det S ≤ β^{n+1} / λ^{n+1}` on `Ω`, since `det S ≥ λ^{n+1}`.
  have hbound : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      ENNReal.ofReal (‖b x‖ ^ finrank ℝ E / ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≤
        ENNReal.ofReal (β ^ finrank ℝ E / lam ^ finrank ℝ E) := by
    filter_upwards [hbβ, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    have hdet := ContinuousLinearMap.pow_finrank_le_det_two_inv_smul_add_adjoint hlam.le
      (hell x hxΩ)
    exact ENNReal.ofReal_le_ofReal (div_le_div₀ (pow_nonneg ((norm_nonneg _).trans hx) _)
      (pow_le_pow_left₀ (norm_nonneg _) hx _) (pow_pos hlam _) hdet)
  have hbA : ∫⁻ x in (Omega : Set E), ENNReal.ofReal
      (‖b x‖ ^ finrank ℝ E / ((2⁻¹ : ℝ) • (A x + (A x).adjoint)).det) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hbound)
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ.measure_lt_top.ne
  exact eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero hp_top
    (by rwa [finrank_euclideanSpace_fin]) g hLg hΩ hpos hbA hc0 hu0 heq

/-- **The a priori estimate for the Dirichlet problem with VMO coefficients.** Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let `2 < p < ∞` with
`n + 1 < p`. Let `A` be bounded by `Λ` and of vanishing mean oscillation on all of `ℝ^{n+1}`, and
elliptic with constant `λ > 0` on an open set `W ⊇ closure Ω`; let `b` and `c` be measurable and
bounded on `Ω`, with `c ≤ 0`. Then there is `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`
solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies
`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO (hp : 2 < p)
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨T, hTae⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  -- Theorem 9.14 for VMO coefficients.
  obtain ⟨D, hD⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry hA
    hAΛ hW hΩW hlam hell hb hbβ hc hcκ
  -- `Ω` is a Lipschitz domain, so `W^{2,p}(Ω) → W^{1,p}(Ω)` is compact.
  have hL : (Omega : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hK : IsCompactOperator (Wkp.lowerOrderL (mu := volume) (Omega := Omega) (p := p) 1) :=
    isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
      (W1p.isCompactOperator_valueL_of_isLipschitzDomain (mu := volume) (p := p) hL hΩ) 1
  -- `T` is injective on zero boundary values by uniqueness, hence bounded below there.
  obtain ⟨κ', hκ', hκb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator hK T
    (fun u hu0 => hD u (T u) hu0 ((eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u _).1 rfl))
    (fun u hu0 hTu =>
      eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_isLipschitzDomain hpn
        hp_top hΩ hL hlam (fun y hy => hell y (hΩW (subset_closure hy))) hbβ hc0 hu0 (by
          filter_upwards [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u 0).1 hTu,
            Lp.coeFn_zero ℝ p (volume.restrict (Omega : Set E))] with x h1 h2
          exact h1.trans h2))
  refine ⟨κ'⁻¹, fun u f hu0 heq => ?_⟩
  have h := hκb u hu0
  rw [(eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hTae u f).2 heq] at h
  rw [inv_mul_eq_div, le_div_iff₀ hκ']
  linarith

/-- The a priori estimate along the segment from the Laplacian to
`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`: if `T₀` and `T₁` realize the two operators on `W^{2,p}(Ω)`,
then for each `t ∈ [0, 1]` the operator `(1 - t) T₀ + t T₁`, which is the operator of the same
form with coefficients `(1 - t) I + t A`, `t b` and `t c`, is bounded below on
`W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. -/
private theorem exists_norm_le_mul_norm_lineMap_apply (hp : 2 < p)
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    {T₀ T₁ : Wkp volume Omega p 2 →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E))}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₁ u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ u, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖ := by
  have hAt : MemVMO (fun x => (1 - t) • ContinuousLinearMap.id ℝ E + t • A x) volume :=
    (memVMO_const _).add (hA.const_smul t)
  obtain ⟨C, hC⟩ :=
    exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_of_memVMO hp hpn hp_top
    hΩ hbdry hAt (Λ := max 1 Λ) (fun y => by
      calc ‖(1 - t) • ContinuousLinearMap.id ℝ E + t • A y‖
          ≤ (1 - t) * 1 + t * Λ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
              rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1, ht.2])]
            · exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (by linarith [ht.2])
            · exact mul_le_mul_of_nonneg_left (hAΛ y) ht.1
        _ ≤ (1 - t) * max 1 Λ + t * max 1 Λ :=
            add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left _ _)
              (by linarith [ht.2])) (mul_le_mul_of_nonneg_left
                (by exact_mod_cast le_max_right _ _) ht.1)
        _ = max 1 Λ := by push_cast; ring)
    hW hΩW (lam := min 1 lam) (lt_min one_pos hlam)
    (fun y hy => min_one_mul_norm_sq_le_inner_one_sub_smul_id_add_smul_apply (hell y hy) ht)
    (b := fun x => t • b x) (β := β) (hb.const_smul t)
    (hbβ.mono fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg (b x), ht.2])
    (c₀ := fun x => t * c₀ x) (κ := κ) (hc.const_mul t)
    (hcκ.mono fun x hx => by
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [abs_nonneg (c₀ x), ht.2])
    (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx)
  exact ⟨C, fun u hu0 => hC u _ hu0
    (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t u)⟩

/-- **The Dirichlet problem in `W^{2,p}` for VMO coefficients** (Chiarenza–Frasca–Longo,
Theorem 4.4, for `p > max 2 (n + 1)`). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}`
graph boundary, and let `2 < p < ∞` with `n + 1 < p`. Let `A` be bounded and of vanishing mean
oscillation on all of `ℝ^{n+1}`, and elliptic with constant `λ > 0` on an open set
`W ⊇ closure Ω`; let `b` and `c` be
measurable and bounded on `Ω`, with `c ≤ 0`. Then for every `f ∈ Lᵖ(Ω)` there is exactly one
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω`. -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq_of_memVMO
    (hp : 2 < p) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    (f : Lp ℝ p (volume.restrict (Omega : Set E))) :
    ∃! u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = f x := by
  have hp1 : 1 < p := ENNReal.one_lt_two.trans hp
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, hT₀⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) (A := fun _ => ContinuousLinearMap.id ℝ E) (Λ := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le) (b := 0)
    (β := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  obtain ⟨T₁, hT₁⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ fun y => hAΛ y) hb hbβ hc hcκ
  have hT₀' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x) :=
    fun u => (hT₀ u).mono fun x hx => by simpa using hx
  -- Each `(1 - t) T₀ + t T₁` is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, and the Laplacian
  -- `T₀` is onto from it, so by the method of continuity `T₁` is bijective from it.
  refine (existsUnique_congr fun u => and_congr_right fun _ =>
    eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1
    (existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => exists_norm_le_mul_norm_lineMap_apply hp hpn hp_top hΩ hbdry hA hAΛ hW hΩW hlam
        hell hb hbβ hc hcκ hc0 hT₀' hT₁ ht) (fun g => ?_) f)
  obtain ⟨u, hu0, hu⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
      hp1 hp_top hΩ hbdry g
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hT₀' u, hu] with x h₁ h₂
  rw [h₁, h₂]

end PDE

end TauCeti

end
