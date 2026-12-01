/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary.VanishingMeanOscillation
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Basic
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Calculus.IteratedGradient.Trace
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Existence
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.Wkp.Peetre

/-!
# The `W^{2,p}` Dirichlet problem for VMO coefficients

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary (`Set.HasC11GraphBoundary`),
and let

`L u = tr (A ∘ D²u) + c u`

with principal coefficients `A` bounded, of vanishing mean oscillation and elliptic on an open set
containing `closure Ω`, neither symmetric nor continuous in general, and `c` bounded, measurable
and `c ≤ 0`. For `p > 2` with `p ≥ n + 1`, this file proves that the Dirichlet problem

`L u = f` in `Ω`, `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`,

has exactly one solution for every `f ∈ Lᵖ(Ω)`
(`TauCeti.PDE.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_mul_eq_of_memVMO`),
and that solutions satisfy `‖u‖_{W^{2,p}(Ω)} ≤ C ‖L u‖_{Lᵖ(Ω)}`
(`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO`). This is
Chiarenza–Frasca–Longo's Theorem 4.4 in this range of exponents, with a zeroth-order term; in the
plane (`n = 1`) it is the whole range `2 < p < ∞`.

## The argument

* **Uniqueness.** For `p ≥ n + 1`, Morrey's embedding gives a solution of `L u = 0` a
  representative continuous up to the boundary and vanishing there, and the weak maximum principle
  for strong solutions in `W^{2,n+1}` makes it vanish
  (`TauCeti.eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_isLipschitzDomain`).
  Neither the continuity of `A` nor its mean oscillation enters here.
* **The a priori estimate.** The global Calderón–Zygmund estimate for VMO coefficients,
  `‖u‖ ≤ C (‖L u‖ + ‖u‖_{Lᵖ})` for `p > 2`
  (`TauCeti.PDE.exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph`), with uniqueness and the
  compactness of `W^{2,p}(Ω) → Lᵖ(Ω)` on the Lipschitz domain `Ω`, bounds `L` below on
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` (Peetre's argument,
  `TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule`). This is Gilbarg–Trudinger's
  Lemma 9.17 for VMO coefficients.
* **The method of continuity.** Along `L_t = (1 - t) Δ + t L`, the coefficients `(1 - t) I + t A`
  and `t c` satisfy the same hypotheses, so each `L_t` is bounded below, uniformly in `t ∈ [0, 1]`
  by compactness (`IsCompact.exists_forall_norm_le_mul_norm_apply`). The Laplacian is onto: on an
  isometric copy of `Ω` in `ℝ × ℝⁿ`, whose graph patches are the `C^{1,1}` boundary charts of
  Gilbarg–Trudinger's Theorem 9.15, that theorem solves `Δu = f`, and the trace of the Hessian is
  invariant under the isometry back to `Ω` (in the `TauCeti.PDE` namespace,
  `exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary`).
  The method of continuity
  (`IsPreconnected.surjective_iff_of_forall_norm_le`) then carries surjectivity from `Δ` to `L`.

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
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace PDE

open Wkp

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

local notation "E'" => EuclideanSpace ℝ (Fin n)

/-- **The Laplacian is onto in `W^{2,p}` on a domain with `C^{1,1}` graph boundary.** For
`1 < p < ∞` and a bounded open `Ω ⊆ ℝ^{n+1}` with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), every `f ∈ Lᵖ(Ω)` is `tr D²u` for some
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. This is Gilbarg–Trudinger's Theorem 9.15 for the Laplacian,
transported from an isometric copy of `Ω` in `ℝ × ℝⁿ`, whose `C^{1,1}` boundary charts are the
graph patches of `Ω` (`Set.HasC11GraphBoundary.exists_affineIsometryEquiv_of_mem_frontier`). -/
theorem exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
    (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    (f : Lp ℝ p ((volume : Measure E).restrict Omega)) :
    ∃ u : Wkp (volume : Measure E) Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        LinearMap.trace ℝ E (iteratedGradient 1 u x) = f x := by
  -- A linear isometry `g` from `ℝ × ℝⁿ` onto `ℝ^{n+1}`, and the copy `Ω' = g⁻¹(Ω)`.
  have hdim : finrank ℝ (WithLp 2 (ℝ × E')) = n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E')).finrank_eq, finrank_prod, finrank_self,
      finrank_euclideanSpace_fin, add_comm]
  set g : WithLp 2 (ℝ × E') ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E'))).reindex (finCongr hdim)).repr
  set Ω' : Opens (WithLp 2 (ℝ × E')) := ⟨g ⁻¹' Omega, Omega.isOpen.preimage g.continuous⟩
  have hΩ'b : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E'))) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hΩ
    exact isBounded_iff_forall_norm_le.2 ⟨R, fun y hy => by simpa using hR (g y) hy⟩
  have hΩΩ' : (Omega : Set E) = g.symm ⁻¹' (Ω' : Set (WithLp 2 (ℝ × E'))) := by
    ext x
    simp [Ω']
  -- Solve `Δu = f` on `Ω'` by Theorem 9.15, with the graph patches of `Ω` carried along `g`.
  refine exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_linearIsometryEquiv
    g.symm hΩΩ' (fun f' => ?_) f
  obtain ⟨u', ⟨hu'0, hu'⟩, -⟩ :=
    existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq hp hp_top
      hΩ'b (fun x hx => exists_affineIsometryEquiv_of_mem_frontier_preimage g (fun y hy => by
        obtain ⟨e, φ, M, h₀, r₀, hey, hh₀, hr₀, hφ0, hφ, hM, hgraph⟩ :=
          hbdry.exists_affineIsometryEquiv_of_mem_frontier finrank_euclideanSpace_fin hy
        exact ⟨e, φ, h₀, r₀, hey, hh₀, hr₀, hφ0, hφ, hM.locallyLipschitz, hgraph⟩) hx)
      (A := fun _ => ContinuousLinearMap.id ℝ _) (fun _ _ => continuousWithinAt_const)
      (fun _ _ => ⟨1, one_pos, fun ξ => by simp⟩)
      (b := 0) (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
      (c := 0) (γ := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
      (ae_of_all _ fun _ => le_rfl) f'
  exact ⟨u', hu'0, hu'.mono fun x hx => by simpa [traceCLM_apply] using hx⟩

/-- The Laplacian maps `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` onto `Lᵖ(Ω)`: the form of
`exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary`
taken by the method of
continuity, for an operator `T₀` realizing `u ↦ tr D²u` and the closed subspace `M` of zero
boundary values. -/
private theorem surjective_comp_subtypeL (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {T₀ : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega)}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x))
    {M : Submodule ℝ (Wkp (volume : Measure E) Omega p 2)}
    (hM : ∀ u, u ∈ M ↔ firstOrder 1 u ∈ w1p0Submodule volume Omega p) :
    Function.Surjective (T₀.comp M.subtypeL) := fun g => by
  obtain ⟨u, hu0, hu⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary hp
      hp_top hΩ hbdry g
  refine ⟨⟨u, (hM u).2 hu0⟩, Lp.ext ?_⟩
  filter_upwards [hT₀ u, hu] with x h₁ h₂
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h₁, h₂]

/-- The operator `u ↦ tr (A ∘ D²u) + c u` on `W^{2,p}(Ω)` for bounded VMO coefficients `A` and
bounded measurable `c`, given by an operator `T` with `T u = f` exactly when the equation holds
almost everywhere on `Ω`. -/
private theorem exists_continuousLinearMap_eq_iff_ae_traceCLM_comp_add_mul_eq {Omega : Opens E}
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {c₀ : E → ℝ}
    {κ : ℝ} (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ) :
    ∃ T : Wkp (volume : Measure E) Omega p 2 →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega),
      (∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x) ∧
      ∀ u f, T u = f ↔ ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x := by
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (Omega := Omega) hA.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
    (ae_of_all _ hAΛ) (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ
  have hT' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T u x = traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x :=
    fun u => (hT u).mono fun x hx => by simpa using hx
  exact ⟨T, hT', fun u f =>
    ⟨fun h => (hT' u).mono fun x hx => by rw [← h, hx],
      fun h => Lp.ext <| by filter_upwards [hT' u, h] with x h₁ h₂ using h₁.trans h₂⟩⟩

/-- **The a priori estimate for the Dirichlet problem with VMO coefficients** (Gilbarg–Trudinger,
Lemma 9.17, for coefficients of vanishing mean oscillation). Let `p > 2` with `p ≥ n + 1`, and let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,1}` graph boundary (`Set.HasC11GraphBoundary`). Let
`A` be a field of endomorphisms of `ℝ^{n+1}` of vanishing mean oscillation, neither symmetric nor
continuous in general, bounded by `Λ` and elliptic with constant `λ > 0` on an open set `W`
containing `closure Ω`, and let `c` be measurable with `|c| ≤ κ` and `c ≤ 0` almost everywhere on
`Ω`. Then there is a constant `C` such that every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` solving
`tr (A ∘ D²u) + c u = f ∈ Lᵖ(Ω)` almost everywhere on `Ω` satisfies
`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`. -/
theorem exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO (hp : 2 < p)
    (hp_top : p ≠ ⊤) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0) :
    ∃ C : ℝ, ∀ (u : Wkp volume Omega p 2) (f : Lp ℝ p (volume.restrict (Omega : Set E))),
      firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x) →
      ‖u‖ ≤ C * ‖f‖ := by
  have hL : (Omega : Set E).IsLipschitzDomain E' :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  -- The operator `T u = tr (A ∘ D²u) + c u` on `W^{2,p}(Ω)`.
  obtain ⟨T, -, hT'⟩ :=
    exists_continuousLinearMap_eq_iff_ae_traceCLM_comp_add_mul_eq (p := p) hA hAΛ hc hcκ
  -- The global estimate `‖u‖ ≤ D₀ (‖T u‖ + ‖u‖_{Lᵖ})`.
  obtain ⟨D₀, hD₀⟩ := exists_norm_le_of_memVMO_of_lipschitzWith_fderiv_graph hp hp_top hΩ hbdry
    hA hAΛ hW hΩW hlam hell (b := 0) (β := 0) aestronglyMeasurable_const
    (ae_of_all _ fun _ => by simp) hc hcκ
  -- `T` is injective on zero boundary values by uniqueness, hence bounded below there.
  obtain ⟨κ', hκ', hκb⟩ := exists_pos_mul_norm_le_of_mem_w1p0Submodule
    (W1p.isCompactOperator_valueL_of_isLipschitzDomain hL hΩ) T
    (fun u hu0 => hD₀ u (T u) hu0 (((hT' u _).1 rfl).mono fun x hx => by simpa using hx))
    (fun u hu0 hTu => eq_zero_of_traceCLM_comp_iteratedGradient_add_mul_eq_zero_of_isLipschitzDomain
      hp_top (by rwa [finrank_euclideanSpace_fin]) hL hΩ
      (ae_restrict_of_forall_mem Omega.isOpen.measurableSet fun x hx ξ hξ =>
        (mul_pos hlam (by positivity)).trans_le (hell x (hΩW (subset_closure hx)) ξ))
      hc0 hu0 (by
        filter_upwards [(hT' u 0).1 hTu, Lp.coeFn_zero ℝ p ((volume : Measure E).restrict Omega)]
          with x h1 h2
        exact h1.trans h2))
  refine ⟨κ'⁻¹, fun u f hu0 heq => ?_⟩
  have h := hκb u hu0
  rw [(hT' u f).2 heq] at h
  rw [inv_mul_eq_div, le_div_iff₀ hκ']
  linarith

/-- The a priori estimate along the segment from the Laplacian to `L u = tr (A ∘ D²u) + c u`: if
`T₀` and `T₁` realize the two operators on `W^{2,p}(Ω)`, then for each `t ∈ [0, 1]` the operator
`(1 - t) T₀ + t T₁`, which is the operator of the same form with coefficients `(1 - t) I + t A` and
`t c`, is bounded below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. -/
private theorem exists_norm_le_mul_norm_lineMap_apply (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) {Omega : Opens E}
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
  obtain ⟨C, hC⟩ := exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO hp
    hp_top hpn hΩ hbdry (A := fun y => (1 - t) • ContinuousLinearMap.id ℝ E + t • A y)
    ((memVMO_const _).add (hA.const_smul t)) (Λ := 1 + Λ)
    (fun y => by
      have h₁ : ‖(1 - t) • ContinuousLinearMap.id ℝ E‖ ≤ 1 - t := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
        exact mul_le_of_le_one_right (sub_nonneg.2 ht.2) ContinuousLinearMap.norm_id_le
      have h₂ : ‖t • A y‖ ≤ t * Λ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left (hAΛ y) ht.1
      push_cast
      linarith [norm_add_le ((1 - t) • ContinuousLinearMap.id ℝ E) (t • A y),
        mul_nonneg (sub_nonneg.2 ht.2) Λ.coe_nonneg, ht.1])
    hW hΩW (lt_min one_pos hlam)
    (fun y hy => min_one_mul_norm_sq_le_inner_smul_id_add_smul_apply ht (hell y hy))
    (c₀ := fun x => t * c₀ x) (hc.const_mul t)
    (hcκ.mono fun x hx => abs_mul_le_of_abs_le_one ((abs_of_nonneg ht.1).trans_le ht.2) hx)
    (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx)
  refine ⟨C, fun u hu0 => hC u _ hu0 ?_⟩
  filter_upwards [ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply (b := 0) hT₀
    (fun u => (hT₁ u).mono fun x hx => by rw [hx, Pi.zero_apply, inner_zero_left, add_zero]) t u]
    with x hx
  rw [← hx, Pi.zero_apply, smul_zero, inner_zero_left, add_zero]

/-- **The Dirichlet problem in `W^{2,p}` for VMO coefficients** (Chiarenza–Frasca–Longo,
Theorem 4.4, for `p > 2` with `p ≥ n + 1`). Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with
`C^{1,1}` graph boundary (`Set.HasC11GraphBoundary`). Let `A` be a field of endomorphisms of
`ℝ^{n+1}` of vanishing mean oscillation, neither symmetric nor continuous in general, bounded by
`Λ` and elliptic with constant `λ > 0` on an open set `W` containing `closure Ω`, and let `c` be
measurable with `|c| ≤ κ` and `c ≤ 0` almost everywhere on `Ω`. Then for every `f ∈ Lᵖ(Ω)` there
is exactly one `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with `tr (A ∘ D²u) + c u = f` almost everywhere on
`Ω`. Its norm is bounded by a multiple of `‖f‖`
(`TauCeti.PDE.exists_norm_le_of_traceCLM_comp_iteratedGradient_add_mul_eq_of_memVMO`). -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_mul_eq_of_memVMO
    (hp : 2 < p) (hp_top : p ≠ ⊤) (hpn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ p) {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) (hbdry : (Omega : Set E).HasC11GraphBoundary)
    {A : E → E →L[ℝ] E} (hA : MemVMO A volume) {Λ : ℝ≥0} (hAΛ : ∀ y, ‖A y‖ ≤ Λ) {W : Set E}
    (hW : IsOpen W) (hΩW : closure (Omega : Set E) ⊆ W) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) {c₀ : E → ℝ} {κ : ℝ}
    (hc : AEStronglyMeasurable c₀ (volume.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂volume.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), c₀ x ≤ 0)
    (f : Lp ℝ p (volume.restrict (Omega : Set E))) :
    ∃! u : Wkp volume Omega p 2, firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set E),
        traceCLM ℝ E (A x ∘L iteratedGradient 1 u x) + c₀ x * value 2 u x = f x := by
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, hT₀⟩ := exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul (p := p)
    (μ := volume) (Omega := Omega) (A := fun _ => ContinuousLinearMap.id ℝ E)
    aestronglyMeasurable_const (ae_of_all _ fun _ => ContinuousLinearMap.norm_id_le) (b := 0)
    (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0)
    aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
  obtain ⟨T₁, hT₁', hT₁f⟩ :=
    exists_continuousLinearMap_eq_iff_ae_traceCLM_comp_add_mul_eq (p := p) hA hAΛ hc hcκ
  have hT₀' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      T₀ u x = LinearMap.trace ℝ E (iteratedGradient 1 u x) :=
    fun u => (hT₀ u).mono fun x hx => by simpa [traceCLM_apply] using hx
  -- The Banach space `M = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and the segment `t ↦ (1 - t) T₀ + t T₁` on it.
  set M := firstOrderW1p0Submodule volume Omega p 1
  have hM : ∀ u, u ∈ M ↔ firstOrder 1 u ∈ w1p0Submodule volume Omega p := fun _ =>
    mem_firstOrderW1p0Submodule
  set T : ℝ → M →L[ℝ] Lp ℝ p ((volume : Measure E).restrict Omega) :=
    fun t => (AffineMap.lineMap T₀ T₁ t).comp M.subtypeL
  have hTc : Continuous T := AffineMap.lineMap_continuous.clm_comp continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hTc.continuousOn
    fun t ht => by
      obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_lineMap_apply hp hp_top hpn hΩ hbdry hA hAΛ hW
        hΩW hlam hell hc hcκ hc0 hT₀' hT₁' ht
      exact ⟨C, fun u => hC u ((hM u).1 u.property)⟩
  -- The Laplacian is onto, and by the method of continuity so is `L`.
  have hsurj₀ : Function.Surjective (T 0) := by
    simpa [T] using surjective_comp_subtypeL (ENNReal.one_lt_two.trans hp) hp_top hΩ hbdry hT₀' hM
  obtain ⟨u, hu⟩ := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hTc.continuousOn hC
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1 hsurj₀ f
  have hTu : T₁ u = f := by simpa [T] using hu
  refine ⟨u, ⟨(hM u).1 u.property, (hT₁f u f).1 hTu⟩, fun v ⟨hv0, hv⟩ => ?_⟩
  -- Uniqueness: `v - u ∈ M` and `T₁ (v - u) = 0`.
  have h := hC 1 (right_mem_Icc.2 zero_le_one) ⟨v - u, M.sub_mem ((hM v).2 hv0) u.property⟩
  simp only [T, AffineMap.lineMap_apply_one, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_sub, (hT₁f v f).2 hv, hTu, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (Subtype.ext_iff.1 (norm_le_zero_iff.1 h))

end PDE

end TauCeti

end
