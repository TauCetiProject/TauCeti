/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
public import TauCeti.Analysis.Holder.OpenSet.Frontier
public import TauCeti.Analysis.Holder.OpenSet.Laplacian
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Holder.C2HolderBoundary.Flattening
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Boundary.CurvedSecondDerivatives
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.LipschitzRepresentative
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Holder

/-!
# Kellogg's theorem on a domain with `C^{2,α}` boundary

Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary Ω α`). This file proves Kellogg's theorem on `Ω`: for every `g` that is
`α`-Hölder on `Ω`, the Dirichlet problem `Δv = g` in `Ω`, `v = 0` on `∂Ω`, has a solution `v` which
is `C²` in `Ω`, whose value, first and second derivatives are bounded on `Ω`, and whose second
derivative is `α`-Hölder on all of `Ω` (in the `TauCeti.PDE` namespace,
`exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary`).
In the language of the Hölder spaces of `Ω`, the Laplacian maps the elements of `C^{2,α}(Ω)`
vanishing on `∂Ω` onto `C^{0,α}(Ω)` (`TauCeti.CkHolderSpaceOn.surjective_laplacianL_comp_subtypeL`).
This is the solvability for `Δ` from which the method of continuity solves the Dirichlet problem in
`C^{2,α}(Ω)` for every uniformly elliptic operator with Hölder coefficients and `c ≤ 0`
(Gilbarg–Trudinger, Theorems 6.8 and 6.14).

## The argument

The solution is the weak solution, shown to be regular up to the boundary.

* **The weak solution.** On the bounded set `Ω`, Lax–Milgram gives `u ∈ H¹₀(Ω)` with
  `-Δu = -g` weakly
  (`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`), after extending
  `g` to an `α`-Hölder function on `closure Ω`.
* **Interior regularity.** `u` agrees almost everywhere with a function `v` that is `C²` in `Ω`
  with `Δv = g` there
  (`TauCeti.PDE.exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith`), and
  `D²v` is `α`-Hölder near each point of `Ω` by the interior Schauder estimate.
* **Regularity at the boundary.** At a frontier point `z`, the shear flattening the boundary graph
  (`Set.HasC2HolderBoundary.exists_isChangeOfVariables_halfSpace`) has `α`-Hölder second
  derivatives, and in its chart `u` is the first-order part of a `W^{2,2}` function whose weak
  gradient and weak Hessian are `α`-Hölder up to the boundary (in the `TauCeti.PDE` namespace,
  `exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables`).
  Since `v` is `C²`, these fields agree with `∇v` and `D²v` almost everywhere, hence everywhere by
  continuity, so `Dv` and `D²v` are bounded near `z` and `D²v` is `α`-Hölder there.
* **Boundary values.** A function of `H¹₀(Ω)` whose `C¹` representative has bounded derivative
  near a boundary point tends to `0` there, since that point is a limit of points outside
  `closure Ω` (`TauCeti.W1p0.tendsto_nhdsWithin_zero_of_norm_fderiv_le`); on a domain with
  `C^{2,α}` boundary every frontier point is such a limit.
* **Assembly.** The closure of `Ω` is compact, so the local Hölder bounds on `D²v` combine to one
  on `Ω` (`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`), and the local bounds on `v`,
  `Dv` and `D²v` to one bound on `Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.18 and Theorems 6.14 and 6.19 (regularity up to the boundary and the Dirichlet problem
  in `C^{2,α}`), Theorem 8.3 (the weak solution).
* O. D. Kellogg, *On the derivatives of harmonic functions on the boundary*, Trans. Amer. Math.
  Soc. 33 (1931), 486–510.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- On a bounded open set, `-Δu = f` has a weak solution `u ∈ H¹₀(Ω)` for every `f ∈ L²(Ω)`. -/
private theorem exists_w1p0_forall_energyFormH1_one_eq (hb : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ u : W1p0 volume Ω 2, ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x := by
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  obtain ⟨u, hu, -⟩ := existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hR (hf.toLp f)
  refine ⟨u, fun v => ((isWeakSolutionDirichlet_iff _ _).1 hu v).trans (integral_congr_ae ?_)⟩
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- **The derivatives at a boundary point.** Let `Ω` have `C^{2,α}` boundary, let `u ∈ H¹₀(Ω)` solve
`-Δu = f` weakly with `f` `α`-Hölder on `closure Ω`, and let `v` be a `C²` representative of `u`
in `Ω`. Each frontier point `z` has an open neighbourhood `V` such that `∇v` and `D²v` agree on
`Ω ∩ V` with fields that are `α`-Hölder on `closure Ω ∩ V`. -/
private theorem exists_eqOn_gradient_and_eqOn_iteratedFDeriv_two_of_mem_frontier
    (hα : 0 < α) (hα1 : α < 1) (hbdry : (Ω : Set E).HasC2HolderBoundary α) {f : E → ℝ}
    {K : ℝ≥0} (hfH : HolderOnWith K α f (closure Ω)) (hf : MemLp f 2 (volume.restrict Ω))
    {u : W1p0 volume Ω 2}
    (hu : ∀ w : W1p0 volume Ω 2, energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2)
      (w : W1p volume Ω 2) = ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x)
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (huv : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v) {z : E}
    (hz : z ∈ frontier (Ω : Set E)) :
    ∃ V : Opens E, z ∈ V ∧
      (∃ (Q : E → E) (C : ℝ≥0), HolderOnWith C α Q (closure Ω ∩ V) ∧ EqOn (∇ v) Q (Ω ∩ V)) ∧
      ∃ (G : E → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (C : ℝ≥0),
        HolderOnWith C α G (closure Ω ∩ V) ∧ EqOn (iteratedFDeriv ℝ 2 v) G (Ω ∩ V) := by
  obtain ⟨U', U, Φ, Ψ, L, KΨ, ν, hΦ, hΨ, hΨΦ, hΦΨ, -, hΨH, hν, himage, hfr, hzU⟩ :=
    hbdry.exists_isChangeOfVariables_halfSpace hz
  obtain ⟨y₀, ⟨hy₀ν, hy₀⟩, rfl⟩ : z ∈ Φ '' ({y | ⟪y, ν⟫ = 0} ∩ U') := hfr ▸ ⟨hz, hzU⟩
  have hν0 : ν ≠ 0 := fun h => by simp [h] at hν
  -- In the chart, the weak gradient and the weak Hessian of `u` have `α`-Hölder representatives.
  obtain ⟨V, hzV, w, hw, ⟨Q, ⟨CQ, hQ⟩, hQae⟩, G, ⟨CG, hG⟩, hGae⟩ :=
    exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables
      hα hα1 hΦ hΨ hΨΦ hΦΨ hν0 (c₀ := 0) himage hΨH hy₀ hy₀ν (W := ⊤) (mem_univ _)
      (a := fun _ => 1) (fun _ _ => contDiffOn_const) (uniformlyEllipticOn_const_one_one _)
      (fun _ _ => ⟨1, one_pos, 0, fun i j => by
        rw [fderiv_fun_const]
        exact HolderWith.const.holderOnWith _⟩) hf
      (fun _ _ => ⟨1, one_pos, K, hfH.mono inter_subset_right⟩) hu
      (fun _ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc u.property)
  set S : Set E := (Ω : Set E) ∩ V
  have hSo : IsOpen S := Ω.isOpen.inter V.isOpen
  have hSΩ : S ⊆ Ω := inter_subset_left
  have hSc : S ⊆ closure Ω ∩ V := inter_subset_inter_left _ subset_closure
  have hwv : W1p.value (Wkp.lowerOrder 1 w) =ᵐ[volume.restrict S] v := by
    rw [hw]
    exact (W1p.value_restrictL_ae inf_le_left _).trans
      (ae_restrict_of_ae_restrict_of_subset hSΩ huv)
  -- The Hölder fields are `∇v` and `D²v` almost everywhere, hence everywhere by continuity.
  set ι := IteratedGradient.toContinuousMultilinearMapₗᵢ E 1
  refine ⟨V, hzV, ⟨Q, CQ, hQ, Measure.eqOn_open_of_ae_eq (μ := volume)
      ((W1p.gradient_ae_eq_of_contDiffOn _ ((hv.mono hSΩ).of_le one_le_two) hwv).symm.trans hQae)
      hSo (((toDual ℝ E).symm.continuous.comp_continuousOn
        (hv.continuousOn_fderiv_of_isOpen Ω.isOpen one_le_two)).mono hSΩ)
      ((hQ.continuousOn hα).mono hSc)⟩,
    fun y => ι (G y), 1 * CG, ι.lipschitzWith.comp_holderOnWith hG,
    Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hSo
      ((ContinuousOn.continuousOn_iteratedFDeriv hv Ω.isOpen le_rfl).mono hSΩ)
      ((ι.continuous.comp_continuousOn (hG.continuousOn hα)).mono hSc)⟩
  filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w (f := v) (hv.mono hSΩ)
    ((Wkp.value_lowerOrder_one w).symm ▸ hwv), hGae] with y h1 h2
  rw [← IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain, ← h1, h2]

/-- **Regularity at a boundary point.** In the setting of
`exists_eqOn_gradient_and_eqOn_iteratedFDeriv_two_of_mem_frontier`, near each frontier point `z`
the first and second derivatives of `v` are bounded in `Ω` and the second derivative is `α`-Hölder
there. -/
private theorem exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_of_mem_frontier
    (hα : 0 < α) (hα1 : α < 1) (hbdry : (Ω : Set E).HasC2HolderBoundary α) {f : E → ℝ}
    {K : ℝ≥0} (hfH : HolderOnWith K α f (closure Ω)) (hf : MemLp f 2 (volume.restrict Ω))
    {u : W1p0 volume Ω 2}
    (hu : ∀ w : W1p0 volume Ω 2, energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2)
      (w : W1p volume Ω 2) = ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x)
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (huv : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v) {z : E}
    (hz : z ∈ frontier (Ω : Set E)) :
    ∃ T ∈ 𝓝 z, (∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 v) (T ∩ Ω)) ∧
      ∃ M : ℝ, ∀ y ∈ T ∩ Ω, ‖fderiv ℝ v y‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 v y‖ ≤ M := by
  obtain ⟨V, hzV, ⟨Q, CQ, hQ, hvQ⟩, G, CG, hG, hvG⟩ :=
    exists_eqOn_gradient_and_eqOn_iteratedFDeriv_two_of_mem_frontier hα hα1 hbdry hfH hf hu hv
      huv hz
  -- On the bounded set `closure Ω ∩ V ∩ B(z, 1)` the Hölder fields are bounded.
  have hB : Bornology.IsBounded (closure (Ω : Set E) ∩ V ∩ ball z 1) :=
    isBounded_ball.subset inter_subset_right
  obtain ⟨MQ, hMQ⟩ := isBounded_iff_forall_norm_le.1
    ((hQ.mono inter_subset_left).isBounded_image hB)
  obtain ⟨MG, hMG⟩ := isBounded_iff_forall_norm_le.1
    ((hG.mono inter_subset_left).isBounded_image hB)
  have hTS : (V : Set E) ∩ ball z 1 ∩ Ω ⊆ (Ω : Set E) ∩ V := fun y hy => ⟨hy.2, hy.1.1⟩
  have hTc : (V : Set E) ∩ ball z 1 ∩ Ω ⊆ closure Ω ∩ V ∩ ball z 1 :=
    fun y hy => ⟨⟨subset_closure hy.2, hy.1.1⟩, hy.1.2⟩
  refine ⟨(V : Set E) ∩ ball z 1, inter_mem (V.isOpen.mem_nhds hzV) (ball_mem_nhds _ one_pos),
    ⟨CG, (hG.mono (hTc.trans inter_subset_left)).congr fun y hy => (hvG (hTS hy)).symm⟩,
    max MQ MG, fun y hy => ⟨?_, ?_⟩⟩
  · rw [← norm_gradient_eq_norm_fderiv, hvQ (hTS hy)]
    exact (hMQ _ (mem_image_of_mem _ (hTc hy))).trans (le_max_left _ _)
  · rw [hvG (hTS hy)]
    exact (hMG _ (mem_image_of_mem _ (hTc hy))).trans (le_max_right _ _)

/-- **Boundary values.** On a domain with `C^{2,α}` boundary, a `C²` representative `v` in `Ω` of a
function of `H¹₀(Ω)` whose derivative is bounded in `Ω` near a frontier point `z` tends to `0` at
`z`. -/
private theorem tendsto_nhdsWithin_zero_of_mem_frontier
    (hbdry : (Ω : Set E).HasC2HolderBoundary α) (u : W1p0 volume Ω 2) {v : E → ℝ}
    (hv : ContDiffOn ℝ 2 v Ω) (huv : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v)
    {z : E} (hz : z ∈ frontier (Ω : Set E)) {T : Set E} (hT : T ∈ 𝓝 z) {M : ℝ}
    (hM : ∀ y ∈ T ∩ Ω, ‖fderiv ℝ v y‖ ≤ M) :
    Tendsto v (𝓝[Ω] z) (𝓝 0) := by
  obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.1 hT
  -- Every frontier point of a Lipschitz domain is a limit of points outside its closure.
  have hzc : z ∈ closure (closure (Ω : Set E))ᶜ := by
    rw [(hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n)
      (by simp)).closure_compl_closure]
    exact fun hzΩ => (Ω.isOpen.frontier_eq ▸ hz).2 hzΩ
  exact W1p0.tendsto_nhdsWithin_zero_of_norm_fderiv_le isClosed_closure subset_closure u hzc hρ
    ((hv.mono inter_subset_left).of_le one_le_two)
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left huv) (M := M.toNNReal)
    fun y hy => (hM y ⟨hρT hy.2, hy.1⟩).trans (Real.le_coe_toNNReal M)

/-- **Regularity near each point of the closure.** Let `Ω` be a domain with `C^{2,α}` boundary, let
`u ∈ H¹₀(Ω)` solve `-Δu = f` weakly with `f` `α`-Hölder on `closure Ω`, and let `v` be a `C²`
representative of `u` in `Ω` with `-Δv = f` there. Every point of `closure Ω` has a neighbourhood
`T` such that `D²v` is `α`-Hölder on `T ∩ Ω` and `v`, `Dv` and `D²v` are bounded there. -/
private theorem exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_and_norm_le
    (hα : 0 < α) (hα1 : α < 1) (hbdry : (Ω : Set E).HasC2HolderBoundary α) {f : E → ℝ}
    {K : ℝ≥0} (hfH : HolderOnWith K α f (closure Ω)) (hf : MemLp f 2 (volume.restrict Ω))
    {u : W1p0 volume Ω 2}
    (hu : ∀ w : W1p0 volume Ω 2, energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2)
      (w : W1p volume Ω 2) = ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x)
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (huv : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v)
    (hΔ : ∀ x ∈ (Ω : Set E), -Δ v x = f x) {y : E} (hy : y ∈ closure (Ω : Set E)) :
    ∃ T ∈ 𝓝 y, (∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 v) (T ∩ Ω)) ∧
      ∃ M : ℝ, ∀ x ∈ T ∩ Ω, ‖v x‖ ≤ M ∧ ‖fderiv ℝ v x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ M := by
  rcases (closure_eq_self_union_frontier (Ω : Set E) ▸ hy : y ∈ (Ω : Set E) ∪ _) with hyΩ | hyF
  · -- Inside `Ω`: the interior Schauder estimate, and continuity on a closed ball.
    obtain ⟨T, hT, L, hL⟩ := exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian hα1
      Ω.isOpen hv (fun x hx => ⟨Ω, Ω.isOpen.mem_nhds hx, K, ((hfH.mono subset_closure).neg).congr
        fun x hx => by rw [Pi.neg_apply, ← hΔ x hx, neg_neg]⟩) hyΩ
    obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (Ω.isOpen.mem_nhds hyΩ) hT)
    have hK := isCompact_closedBall y r
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hv.continuousOn.mono (hrT.trans
      inter_subset_left))
    obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
      ((hv.continuousOn_fderiv_of_isOpen Ω.isOpen one_le_two).mono (hrT.trans inter_subset_left))
    obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hv Ω.isOpen le_rfl).mono
        (hrT.trans inter_subset_left))
    refine ⟨closedBall y r, closedBall_mem_nhds y hr,
      ⟨L, hL.mono fun x hx => (hrT hx.1).2⟩, max M₀ (max M₁ M₂), fun x hx => ⟨?_, ?_, ?_⟩⟩
    · exact (hM₀ x hx.1).trans (le_max_left _ _)
    · exact (hM₁ x hx.1).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hM₂ x hx.1).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- At the frontier: the flattened regularity, and the boundary value `0` bounds `v` nearby.
  obtain ⟨T, hT, hL, M, hM⟩ := exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_of_mem_frontier
    hα hα1 hbdry hfH hf hu hv huv hyF
  have hlim := tendsto_nhdsWithin_zero_of_mem_frontier hbdry u hv huv hyF hT
    fun x hx => (hM x hx).1
  obtain ⟨T', hT', hT'Ω⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hlim (closedBall_mem_nhds (0 : ℝ) one_pos))
  refine ⟨T ∩ T', inter_mem hT hT', hL.imp fun L h => h.mono
    (inter_subset_inter_left _ inter_subset_left), max 1 M, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have hx' := hT'Ω ⟨hx.1.2, hx.2⟩
    rw [mem_preimage, mem_closedBall_zero_iff] at hx'
    exact hx'.trans (le_max_left _ _)
  · exact (hM x ⟨hx.1.1, hx.2⟩).1.trans (le_max_right _ _)
  · exact (hM x ⟨hx.1.1, hx.2⟩).2.trans (le_max_right _ _)

/-- **Kellogg's theorem on a domain with `C^{2,α}` boundary.** Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}`
be a bounded open set with `C^{2,α}` boundary. For every `g` which is `α`-Hölder on `Ω`, there is a
solution `v` of the Dirichlet problem `Δv = g` in `Ω`, `v = 0` on `∂Ω`, which is `C²` in `Ω`, with
`v`, `Dv` and `D²v` bounded on `Ω` and `D²v` `α`-Hölder on `Ω`. The boundary condition holds in the
sense that `v(y) → 0` as `y` tends to a frontier point within `Ω`. -/
theorem exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary
    (hα : 0 < α) (hα1 : α < 1) (hb : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC2HolderBoundary α) {g : E → ℝ} {K : ℝ≥0}
    (hg : HolderOnWith K α g Ω) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v Ω ∧ (∀ y ∈ (Ω : Set E), Δ v y = g y) ∧
      (∀ z ∈ frontier (Ω : Set E), Tendsto v (𝓝[Ω] z) (𝓝 0)) ∧
      (∃ M : ℝ, ∀ y ∈ (Ω : Set E),
        ‖v y‖ ≤ M ∧ ‖fderiv ℝ v y‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 v y‖ ≤ M) ∧
      ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 v) Ω := by
  -- Extend `g` to `closure Ω`, where it is bounded, hence square integrable on `Ω`.
  obtain ⟨g', hg'g, hg'⟩ := hg.exists_eqOn_holderOnWith_closure hα
  have hc := hb.isCompact_closure
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (hg'.continuousOn hα)
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hf : MemLp (-g') 2 (volume.restrict Ω) :=
    MemLp.of_bound (((hg'.continuousOn hα).mono subset_closure).neg.aestronglyMeasurable
      Ω.isOpen.measurableSet) B ((ae_restrict_iff' Ω.isOpen.measurableSet).2
        (ae_of_all _ fun x hx => by rw [Pi.neg_apply, norm_neg]; exact hB x (subset_closure hx)))
  -- The weak solution of `-Δu = -g` and its `C²` representative in `Ω`.
  obtain ⟨u, hu⟩ := exists_w1p0_forall_energyFormH1_one_eq hb hf
  obtain ⟨v, hv, huv, hΔ⟩ :=
    exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith hα hα1 hf
      (fun x hx => ⟨Ω, Ω.isOpen.mem_nhds hx, K, (hg'.mono subset_closure).neg⟩) hu
  have hloc := fun y (hy : y ∈ closure (Ω : Set E)) =>
    exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_and_norm_le hα hα1 hbdry hg'.neg hf hu hv
      huv hΔ hy
  refine ⟨v, hv, fun y hy => ?_, fun z hz => ?_, ?_,
    hc.exists_holderOnWith_of_forall_mem_nhds_inter subset_closure fun y hy => ?_⟩
  · rw [← hg'g hy, ← neg_neg (Δ v y), hΔ y hy, Pi.neg_apply, neg_neg]
  · obtain ⟨T, hT, -, M, hM⟩ := hloc z (frontier_subset_closure hz)
    exact tendsto_nhdsWithin_zero_of_mem_frontier hbdry u hv huv hz hT fun y hy => (hM y hy).2.1
  · -- The local bounds near the points of the compact `closure Ω` give one bound on `Ω`.
    obtain ⟨M, hM⟩ := hc.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
      (p := fun M x => x ∈ (Ω : Set E) →
        ‖v x‖ ≤ M ∧ ‖fderiv ℝ v x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ M)
      (fun M M' hMM' x h hx => (h hx).imp (·.trans hMM') fun h => h.imp (·.trans hMM')
        (·.trans hMM')) fun y hy => by
        obtain ⟨T, hT, -, M, hM⟩ := hloc y hy
        exact ⟨M, eventually_nhdsWithin_of_eventually_nhds
          (Filter.eventually_of_mem hT fun x hxT hx => hM x ⟨hxT, hx⟩)⟩
    exact ⟨M, fun y hy => hM y (subset_closure hy) hy⟩
  · obtain ⟨T, hT, hL, -⟩ := hloc y hy
    exact ⟨T, hT, hL⟩

end PDE

namespace CkHolderSpaceOn

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Kellogg's theorem.** Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with
`C^{2,α}` boundary. Then the Laplacian maps the elements of `C^{2,α}(Ω)` vanishing on `∂Ω` onto
`C^{0,α}(Ω)`: the Dirichlet problem `Δu = f` in `Ω`, `u = 0` on `∂Ω`, has a solution
`u ∈ C^{2,α}(Ω)` for every `f ∈ C^{0,α}(Ω)`. -/
theorem surjective_laplacianL_comp_subtypeL (hα : 0 < α) (hα1 : α < 1)
    (hb : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC2HolderBoundary α) :
    Function.Surjective
      (laplacianL α Ω ℝ ∘L (vanishingOnFrontierSubmodule 2 α Ω ℝ).subtypeL) := by
  intro f
  obtain ⟨g, hgf, hgH, -⟩ := f.exists_holderOnWith_closure_and_norm_le hα
  obtain ⟨v, hv, hΔv, hv0, ⟨M, hM⟩, L, hL⟩ :=
    PDE.exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary
      hα hα1 hb hbdry (hgH.mono subset_closure)
  have hbdd (i : ℕ) (hi : i ≤ 2) : ∃ C, ∀ x : Ω, ‖_root_.iteratedFDeriv ℝ i v x‖ ≤ C := by
    refine ⟨M, fun x => ?_⟩
    interval_cases i
    · rw [_root_.norm_iteratedFDeriv_zero]
      exact (hM x x.property).1
    · rw [_root_.norm_iteratedFDeriv_one]
      exact (hM x x.property).2.1
    · exact (hM x x.property).2.2
  set u := ofContDiffOn v hv hbdd ⟨L, HolderWith.restrict_iff.2 hL⟩
  have hu (y : E) (hy : y ∈ (Ω : Set E)) : u.extend y = v y := by
    rw [u.extend_apply_of_mem hy]
    exact ofContDiffOn_apply _ _ _ _ ⟨y, hy⟩
  -- `u` vanishes on `∂Ω`, since `v` tends to `0` there.
  have huX : u ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ :=
    (mem_vanishingOnFrontierSubmodule_iff).2 fun x hx => (hv0 x hx).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (hu y hy).symm)
  refine ⟨⟨u, huX⟩, HolderSpace.ext fun x => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [laplacianL_apply u x (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds x.property) hu),
    hΔv x x.property, hgf]

end CkHolderSpaceOn

end TauCeti
