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
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry

/-!
# The `W^{2,p}` Dirichlet problem for coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

have principal coefficients `A` that are bounded, of vanishing mean oscillation and uniformly
elliptic on a neighbourhood of `closure Ω`, neither symmetric nor continuous in general, and
lower-order coefficients `b`, `c` that are bounded and measurable with `c ≤ 0`. For an exponent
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
  It applies since `det ((A + A†) / 2) ≥ λ^{n+1}`
  (`ContinuousLinearMap.pow_finrank_le_det_two_inv_smul_add_adjoint`), so that `|b|^{n+1} / det`
  is bounded. Neither continuity nor vanishing mean oscillation of `A` is used here.
* **The a priori estimate.** The global estimate `‖u‖ ≤ C (‖L u‖ + ‖u‖_{Lᵖ})`
  (`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), Rellich–Kondrachov on the
  Lipschitz domain `Ω` and uniqueness remove `‖u‖_{Lᵖ}` by Peetre's argument
  (`TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`).
* **The Laplacian.** A linear isometry `g` of `ℝ^{n+1}` onto `ℝ × ℝⁿ` carries `Ω` to an open set
  whose boundary charts (`Set.HasC11GraphBoundary.exists_chart_of_mem_frontier`) are those of the
  `W^{2,p}` theory for continuous coefficients, where `Δ` is onto; transporting back along `g`
  keeps the trace of the Hessian.
* **The method of continuity.** Along `L_t = (1 - t) Δ + t L`, `t ∈ [0, 1]`, the coefficients
  `(1 - t) I + t A`, `t b`, `t c` are of the same kind, so each `L_t` is bounded below on
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. Compactness of `[0, 1]` makes the bound uniform
  (`IsCompact.exists_forall_norm_le_mul_norm_apply`), and the surjectivity of `Δ` passes to `L`
  (`IsPreconnected.surjective_iff_of_forall_norm_le`).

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

/-- A linear isometry of `ℝ^{n+1}` onto the model space `ℝ × ℝⁿ` of Lipschitz domains. -/
private def modelIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))).reindex
    (finCongr (by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).finrank_eq, finrank_prod,
        finrank_self, finrank_euclideanSpace_fin, add_comm]))).repr.symm

/-- The image under `modelIsometry n` of a set with `C^{1,1}` graph boundary has, at each frontier
point, a boundary chart whose graph is differentiable with locally Lipschitz derivative: the
charts of `Set.HasC11GraphBoundary.exists_chart_of_mem_frontier`, composed with the isometry. -/
private theorem exists_chart_of_mem_frontier_preimage {Ω : Set E} (hbdry : Ω.HasC11GraphBoundary)
    {y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    (hy : y ∈ frontier ((modelIsometry n).symm ⁻¹' Ω)) :
    ∃ (e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ᵃⁱ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (h₀ r₀ : ℝ),
      e y = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
        LocallyLipschitz (fderiv ℝ φ) ∧
        ∀ z ∈ normalCylinder h₀ r₀,
          (e.symm z ∈ (modelIsometry n).symm ⁻¹' Ω ↔ φ z.snd < z.fst) := by
  set g := modelIsometry n
  have hy' : g.symm y ∈ frontier Ω := by
    have h := g.symm.toHomeomorph.preimage_frontier Ω
    rw [LinearIsometryEquiv.coe_toHomeomorph] at h
    rw [← mem_preimage, h]
    exact hy
  obtain ⟨e, γ, h₀, r₀, K, hex, hh₀, hr₀, hγ0, hγ, hK, hmem⟩ :=
    hbdry.exists_chart_of_mem_frontier finrank_euclideanSpace_fin hy'
  refine ⟨g.symm.toAffineIsometryEquiv.trans e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ,
    hK.locallyLipschitz, fun z hz => ?_⟩
  simpa using hmem z hz

/-- A bounded set with `C^{1,1}` graph boundary is carried by `modelIsometry n` onto a Lipschitz
domain of the model space. -/
private theorem exists_isLipschitzDomainWith_image {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    (hbdry : Ω.HasC11GraphBoundary) : ∃ L, (modelIsometry n '' Ω).IsLipschitzDomainWith L := by
  have hΩ' := (modelIsometry n).lipschitzWith.isBounded_image hΩ
  rw [LinearIsometryEquiv.image_eq_preimage_symm] at hΩ' ⊢
  exact exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv hΩ' fun y hy =>
    exists_chart_of_mem_frontier_preimage hbdry hy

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
  set g := modelIsometry n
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
      hΩ' (fun y hy =>
        exists_chart_of_mem_frontier_preimage hbdry hy)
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
`Ω ⊆ ℝ^{n+1}` with `C^{1,1}` graph boundary, let `n + 1 < p < ∞`, let `A` be elliptic with
constant `λ > 0` on `Ω`, with no regularity in `x`, and let `b` be bounded and `c ≤ 0`. A
solution `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` of `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = 0` vanishes. -/
theorem eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_hasC11GraphBoundary
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E))
    (hbdry : (Omega : Set E).HasC11GraphBoundary) {A : E → E →L[ℝ] E} {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ (Omega : Set E), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {b : E → E} {β : ℝ}
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set E), ‖b x‖ ≤ β) {c₀ : E → ℝ}
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) {u : Wkp volume Omega p 2}
    (hu0 : firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c₀ x * value 2 u x = 0) :
    u = 0 := by
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_image hΩ hbdry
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
    (by rwa [finrank_euclideanSpace_fin]) (modelIsometry n) hL hΩ hpos hbA hc0 hu0 heq

/-- **The a priori estimate for the Dirichlet problem with VMO coefficients.** Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary, and let `2 < p < ∞` with
`n + 1 < p`. Let `A` be bounded by `Λ`, of vanishing mean oscillation, and elliptic with constant
`λ > 0` on an open set `W ⊇ closure Ω`; let `b` and `c` be measurable and bounded on `Ω`, with
`c ≤ 0`. Then there is `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies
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
      eq_zero_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq_zero_of_hasC11GraphBoundary hpn
        hp_top hΩ hbdry hlam (fun y hy => hell y (hΩW (subset_closure hy))) hbβ hc0 hu0 (by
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
    hW hΩW (lam := min 1 lam) (lt_min one_pos hlam) (fun y hy ξ => by
      have hm₁ : min 1 lam * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
      have hm₂ : min 1 lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hell y hy ξ)
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      nlinarith [mul_le_mul_of_nonneg_left hm₁ (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left hm₂ ht.1])
    (b := fun x => t • b x) (β := β) (hb.const_smul t)
    (hbβ.mono fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg (b x), ht.2])
    (c₀ := fun x => t * c₀ x) (κ := κ) (hc.const_mul t)
    (hcκ.mono fun x hx => by
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [abs_nonneg (c₀ x), ht.2])
    (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx)
  refine ⟨C, fun u hu0 => hC u _ hu0 ?_⟩
  rw [AffineMap.lineMap_apply_module]
  filter_upwards [hT₀ u, hT₁ u, Lp.coeFn_add ((1 - t) • T₀ u) (t • T₁ u),
    Lp.coeFn_smul (1 - t) (T₀ u), Lp.coeFn_smul t (T₁ u)] with x h₀ h₁ hadd hs₀ hs₁
  simp only [add_apply, smul_apply, hadd, Pi.add_apply, hs₀, hs₁, Pi.smul_apply, h₀, h₁,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
    map_add, map_smul, traceCLM_apply, smul_eq_mul, real_inner_smul_left]
  ring

/-- **The Dirichlet problem in `W^{2,p}` for VMO coefficients** (Chiarenza–Frasca–Longo,
Theorem 4.4, for `p > max 2 (n + 1)`). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}`
graph boundary, and let `2 < p < ∞` with `n + 1 < p`. Let `A` be bounded, of vanishing mean
oscillation, and elliptic with constant `λ > 0` on an open set `W ⊇ closure Ω`; let `b` and `c` be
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
  -- The Banach space `M = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and the segment `t ↦ (1 - t) T₀ + t T₁` on it.
  set M : Submodule ℝ (Wkp volume Omega p 2) :=
    (w1p0Submodule volume Omega p).toSubmodule.comap (firstOrderL 1).toLinearMap
  have hM : ∀ u, u ∈ M ↔ firstOrder 1 u ∈ w1p0Submodule volume Omega p := fun u => by
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, firstOrderL_apply,
      ClosedSubmodule.mem_toSubmodule_iff]
  have : CompleteSpace M :=
    ((w1p0Submodule volume Omega p).isClosed.preimage (firstOrderL 1).continuous).completeSpace_coe
  set T : ℝ → M →L[ℝ] Lp ℝ p (volume.restrict (Omega : Set E)) :=
    fun t => (AffineMap.lineMap T₀ T₁ t).comp M.subtypeL
  have hTc : Continuous T := AffineMap.lineMap_continuous.clm_comp continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hTc.continuousOn
    fun t ht => by
      obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_lineMap_apply hp hpn hp_top hΩ hbdry hA hAΛ hW
        hΩW hlam hell hb hbβ hc hcκ hc0 hT₀' hT₁ ht
      exact ⟨C, fun u => hC u ((hM u).1 u.property)⟩
  -- The Laplacian is onto, and by the method of continuity so is `L`.
  have hsurj₀ : Function.Surjective (T 0) := fun g => by
    obtain ⟨u, hu0, hu⟩ :=
      exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
        hp1 hp_top hΩ hbdry g
    refine ⟨⟨u, (hM u).2 hu0⟩, Lp.ext ?_⟩
    filter_upwards [hT₀' u, hu] with x h₁ h₂
    simp only [T, AffineMap.lineMap_apply_zero, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, h₁, h₂]
  obtain ⟨u, hu⟩ := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hTc.continuousOn hC
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1 hsurj₀ f
  have hTu : T₁ u = f := by simpa [T] using hu
  refine ⟨u, ⟨(hM u).1 u.property, ?_⟩, fun v ⟨hv0, hv⟩ => ?_⟩
  · exact (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1 hTu
  -- Uniqueness: `v - u ∈ M` and `T₁ (v - u) = 0`.
  have hTv : T₁ v = f := (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ v f).2 hv
  have h := hC 1 (right_mem_Icc.2 zero_le_one) ⟨v - u, M.sub_mem ((hM v).2 hv0) u.property⟩
  simp only [T, AffineMap.lineMap_apply_one, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_sub, hTv, hTu, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (Subtype.ext_iff.1 (norm_le_zero_iff.1 h))

end PDE

end TauCeti

end
