/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
public import TauCeti.Analysis.Holder.OpenSet.Frontier
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Holder.C2HolderBoundary.Flattening
import TauCeti.Analysis.PDE.Regularity.Boundary.CurvedSecondDerivatives
import TauCeti.Analysis.PDE.Regularity.Hessian.DivergenceForm
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.LipschitzRepresentative
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Holder

/-!
# `C^{2,α}` regularity of the Dirichlet problem on a domain with `C^{2,α}` boundary

Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`). Let `a` be uniformly elliptic on an open set `W ⊇ closure Ω`, with
entries of class `C¹` on `W` whose first derivatives are `α`-Hölder near each point of `W`, and let
`f` be `α`-Hölder on `Ω`. This file proves that the weak solution `u ∈ H¹₀(Ω)` of the Dirichlet
problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, `u = 0` on `∂Ω`,

that is `∫_Ω ⟨a ∇u, ∇v⟩ = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`, lies in `C^{2,α}(Ω)` (in the
`TauCeti.PDE` namespace,
`exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary`): `u`
agrees almost everywhere with a function `g` which is `C²` in `Ω`, tends to `0` at every point of
`∂Ω`, whose value and first and second derivatives are bounded on `Ω`, and whose second derivative
is `α`-Hölder on `Ω`. In the language of the Hölder spaces of `Ω`, `u` is represented by an element
of `C^{2,α}(Ω)` vanishing on `∂Ω`
(`exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_hasC2HolderBoundary`). This is the
divergence-form counterpart of Gilbarg–Trudinger's Theorem 6.19: up to a `C^{2,α}` boundary, weak
solutions of divergence-form equations with `C^{1,α}` coefficients are classical solutions in
`C^{2,α}(Ω)`.

## The argument

* **Interior.** The weak solution agrees almost everywhere on `Ω` with a function `g` that is `C²`
  in `Ω`, with `D²g` `α`-Hölder on every compact subset of `Ω`
  (`TauCeti.PDE.exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_contDiffOn`).
* **At the boundary.** Near a frontier point `z`, a shear flattening the boundary
  (`Set.HasC2HolderBoundary.exists_isChangeOfVariables_halfSpace`) brings the Sobolev form of
  `C^{2,α}` regularity up to a curved boundary
  (`exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables`, in
  the `TauCeti.PDE` namespace):
  near `z` the weak gradient and the weak Hessian of `u` agree almost everywhere on `Ω` with fields
  `Q` and `G` that are `α`-Hölder on `closure Ω`. Weak derivatives of the `C²` function `g` are its
  classical derivatives, so `∇g = Q` and `D²g = G` on `Ω` near `z`, almost everywhere and hence
  everywhere by continuity.
* **Boundary values.** Since `u ∈ H¹₀(Ω)` has bounded gradient near `z`, and `z` is a limit of
  points outside `closure Ω` because a `C^{2,α}` domain is a Lipschitz domain, `u` has a Lipschitz
  representative near `z` vanishing at `z`
  (`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`). It is `g` on `Ω` near `z`,
  so `g` is bounded there and tends to `0` at `z`.
* **Gluing.** The local Hölder bounds near the points of the compact set `closure Ω` patch to one
  Hölder bound on `Ω` (`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`), and the local
  bounds on `g`, `Dg` and `D²g` patch in the same way.

## Main declarations

* `exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary`, in the
  `TauCeti.PDE` namespace: the classical `C^{2,α}` representative of the weak solution.
* `exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_hasC2HolderBoundary`, in the same
  namespace: the weak solution is an element of `C^{2,α}(Ω)` vanishing on `∂Ω`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.18 and Theorem 6.19 (regularity up to a `C^{2,α}` boundary), Theorem 8.34 (the weak
  formulation of the Dirichlet problem).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2 (regularity up to the boundary by
  flattening).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The derivatives at a boundary point.** Let `Ω` have `C^{2,α}` boundary, let `u ∈ H¹₀(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f` weakly, with `a` of class `C^{1,α}` and uniformly elliptic on an open set `W` and
`f` `α`-Hölder on `closure Ω`, and let `g` be a `C²` representative of `u` in `Ω`. Each frontier
point `z ∈ W` has an open neighbourhood `V` such that `∇g` and `D²g` agree on `Ω ∩ V` with fields
that are `α`-Hölder on `closure Ω ∩ V`. -/
private theorem exists_eqOn_gradient_and_eqOn_iteratedFDeriv_two_of_mem_frontier
    (hα : 0 < α) (hα1 : α < 1) (hbdry : (Ω : Set E).HasC2HolderBoundary α) {W : Opens E}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) W) (hell : UniformlyEllipticOn W a lam Lam)
    (hda : ∀ x ∈ W, ∃ ρ > 0, ∃ C : ℝ≥0, ∀ i j,
      HolderOnWith C α (fderiv ℝ fun y => a y i j) (ball x ρ))
    {f : E → ℝ} {K : ℝ≥0} (hfH : HolderOnWith K α f (closure Ω))
    (hf : MemLp f 2 (volume.restrict Ω)) {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x)
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g Ω)
    (hug : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] g) {z : E}
    (hz : z ∈ frontier (Ω : Set E)) (hzW : z ∈ W) :
    ∃ V : Opens E, z ∈ V ∧
      (∃ (Q : E → E) (C : ℝ≥0), HolderOnWith C α Q (closure Ω ∩ V) ∧ EqOn (∇ g) Q (Ω ∩ V)) ∧
      ∃ (G : E → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) (C : ℝ≥0),
        HolderOnWith C α G (closure Ω ∩ V) ∧ EqOn (iteratedFDeriv ℝ 2 g) G (Ω ∩ V) := by
  obtain ⟨U', U, Φ, Ψ, L, KΨ, ν, hΦ, hΨ, hΨΦ, hΦΨ, -, hΨH, hν, himage, hfr, hzU⟩ :=
    hbdry.exists_isChangeOfVariables_halfSpace hz
  obtain ⟨y₀, ⟨hy₀ν, hy₀⟩, rfl⟩ : z ∈ Φ '' ({y | ⟪y, ν⟫_ℝ = 0} ∩ U') := hfr ▸ ⟨hz, hzU⟩
  have hν0 : ν ≠ 0 := fun h => by simp [h] at hν
  -- In the chart, the weak gradient and the weak Hessian of `u` have `α`-Hölder representatives.
  obtain ⟨V, hzV, w, hw, ⟨Q, ⟨CQ, hQ⟩, hQae⟩, G, ⟨CG, hG⟩, hGae⟩ :=
    exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables
      hα hα1 hΦ hΨ hΨΦ hΦΨ hν0 (c₀ := 0) himage hΨH hy₀ hy₀ν hzW ha hell hda hf
      (fun _ _ => ⟨1, one_pos, K, hfH.mono inter_subset_right⟩) hu
      (fun _ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc u.property)
  set S : Set E := (Ω : Set E) ∩ V
  have hSo : IsOpen S := Ω.isOpen.inter V.isOpen
  have hSΩ : S ⊆ Ω := inter_subset_left
  have hSc : S ⊆ closure Ω ∩ V := inter_subset_inter_left _ subset_closure
  have hwg : W1p.value (Wkp.lowerOrder 1 w) =ᵐ[volume.restrict S] g := by
    rw [hw]
    exact (W1p.value_restrictL_ae inf_le_left _).trans
      (ae_restrict_of_ae_restrict_of_subset hSΩ hug)
  -- The Hölder fields are `∇g` and `D²g` almost everywhere, hence everywhere by continuity.
  set ι := IteratedGradient.toContinuousMultilinearMapₗᵢ E 1
  refine ⟨V, hzV, ⟨Q, CQ, hQ, Measure.eqOn_open_of_ae_eq (μ := volume)
      ((W1p.gradient_ae_eq_of_contDiffOn _ ((hg.mono hSΩ).of_le one_le_two) hwg).symm.trans hQae)
      hSo (((toDual ℝ E).symm.continuous.comp_continuousOn
        (hg.continuousOn_fderiv_of_isOpen Ω.isOpen one_le_two)).mono hSΩ)
      ((hQ.continuousOn hα).mono hSc)⟩,
    fun y => ι (G y), 1 * CG, ι.lipschitzWith.comp_holderOnWith hG,
    Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hSo
      ((ContinuousOn.continuousOn_iteratedFDeriv hg Ω.isOpen le_rfl).mono hSΩ)
      ((ι.continuous.comp_continuousOn (hG.continuousOn hα)).mono hSc)⟩
  filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w (f := g) (hg.mono hSΩ)
    ((Wkp.value_lowerOrder_one w).symm ▸ hwg), hGae] with y h1 h2
  rw [← IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain, ← h1, h2]

/-- **Boundary values.** On a domain with `C^{2,α}` boundary, let `g` be a `C¹` representative in
`Ω` of a function `u ∈ H¹₀(Ω)` whose derivative is bounded by `M` on `Ω ∩ B(z, ρ)` for a frontier
point `z`. Then `|g| ≤ M ρ` on `Ω ∩ B(z, ρ)`, and `g` tends to `0` at `z`. -/
private theorem norm_le_and_tendsto_of_mem_frontier (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    (u : W1p0 volume Ω 2) {g : E → ℝ} (hg : ContDiffOn ℝ 1 g Ω)
    (hug : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] g) {z : E}
    (hz : z ∈ frontier (Ω : Set E)) {ρ : ℝ} (hρ : 0 < ρ) {M : ℝ≥0}
    (hM : ∀ y ∈ (Ω : Set E) ∩ ball z ρ, ‖fderiv ℝ g y‖ ≤ M) :
    (∀ y ∈ (Ω : Set E) ∩ ball z ρ, ‖g y‖ ≤ M * ρ) ∧ Tendsto g (𝓝[Ω] z) (𝓝 0) := by
  -- Every frontier point of a Lipschitz domain is a limit of points outside its closure.
  have hzc : z ∈ closure (closure (Ω : Set E))ᶜ := by
    rw [(hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n)
      (by simp)).closure_compl_closure]
    exact fun hzΩ => (Ω.isOpen.frontier_eq ▸ hz).2 hzΩ
  -- The weak gradient of `u` is `∇g` on `Ω`, so it is bounded by `M` on `Ω ∩ B(z, ρ)`.
  have hgrad := (ae_restrict_iff' Ω.isOpen.measurableSet).1
    (W1p.gradient_ae_eq_of_contDiffOn _ hg hug)
  obtain ⟨u', hu', hL, hu'z⟩ := W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le
    isClosed_closure subset_closure u hzc hρ (M := M) (by
      filter_upwards [hgrad] with y hy hyS
      rw [hy hyS.1, norm_gradient_eq_norm_fderiv]
      exact hM y hyS)
  -- The Lipschitz representative vanishing at `z` is `g` on `Ω ∩ B(z, ρ)`.
  have heq : EqOn u' g ((Ω : Set E) ∩ ball z ρ) := by
    set S := (Ω : Set E) ∩ ball z ρ
    have h₁ : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict S] u' :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hu'
    have h₂ : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict S] g :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hug
    exact Measure.eqOn_open_of_ae_eq (μ := volume) (h₁.symm.trans h₂)
      (Ω.isOpen.inter isOpen_ball) (hL.continuousOn.mono inter_subset_right)
      (hg.continuousOn.mono inter_subset_left)
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [← heq hy, ← sub_zero (u' y), ← hu'z]
    exact (hL.norm_sub_le hy.2 (mem_ball_self hρ)).trans
      (mul_le_mul_of_nonneg_left (mem_ball.1 hy.2).le M.coe_nonneg)
  refine (((hL.continuousOn.continuousAt (ball_mem_nhds z hρ)).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_).trans (by rw [hu'z])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z hρ)]
    with y hyΩ hyb
  exact heq ⟨hyΩ, hyb⟩

/-- **Regularity near each point of the closure.** In the setting of
`exists_eqOn_gradient_and_eqOn_iteratedFDeriv_two_of_mem_frontier`, with `closure Ω ⊆ W`, let `g`
be a `C²` representative of `u` in `Ω` whose second derivative is `α`-Hölder on every compact subset
of `Ω`. Every point of `closure Ω` has a neighbourhood `T` such that `D²g` is `α`-Hölder on `T ∩ Ω`
and `g`, `Dg` and `D²g` are bounded there. -/
private theorem exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_and_norm_le
    (hα : 0 < α) (hα1 : α < 1) (hbdry : (Ω : Set E).HasC2HolderBoundary α) {W : Opens E}
    (hΩW : closure (Ω : Set E) ⊆ W) {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) W) (hell : UniformlyEllipticOn W a lam Lam)
    (hda : ∀ x ∈ W, ∃ ρ > 0, ∃ C : ℝ≥0, ∀ i j,
      HolderOnWith C α (fderiv ℝ fun y => a y i j) (ball x ρ))
    {f : E → ℝ} {K : ℝ≥0} (hfH : HolderOnWith K α f (closure Ω))
    (hf : MemLp f 2 (volume.restrict Ω)) {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x)
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g Ω)
    (hug : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] g)
    (hgK : ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ 2 g) K)
    {y : E} (hy : y ∈ closure (Ω : Set E)) :
    ∃ T ∈ 𝓝 y, (∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 g) (T ∩ Ω)) ∧
      ∃ M : ℝ, ∀ x ∈ T ∩ Ω, ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ M := by
  rcases (closure_eq_self_union_frontier (Ω : Set E) ▸ hy : y ∈ (Ω : Set E) ∪ _) with hyΩ | hyF
  · -- Inside `Ω`: interior regularity, and continuity on a closed ball.
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hyΩ)
    have hK := isCompact_closedBall y r
    obtain ⟨L, hL⟩ := hgK _ hrΩ hK
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hrΩ)
    obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
      ((hg.continuousOn_fderiv_of_isOpen Ω.isOpen one_le_two).mono hrΩ)
    obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hg Ω.isOpen le_rfl).mono hrΩ)
    refine ⟨closedBall y r, closedBall_mem_nhds y hr, ⟨L, hL.mono inter_subset_left⟩,
      max M₀ (max M₁ M₂), fun x hx => ⟨?_, ?_, ?_⟩⟩
    · exact (hM₀ x hx.1).trans (le_max_left _ _)
    · exact (hM₁ x hx.1).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hM₂ x hx.1).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- At the frontier: the flattened regularity, and the boundary value `0` bounds `g` nearby.
  obtain ⟨V, hyV, ⟨Q, CQ, hQ, hgQ⟩, G, CG, hG, hgG⟩ :=
    exists_eqOn_gradient_and_eqOn_iteratedFDeriv_two_of_mem_frontier hα hα1 hbdry ha hell hda hfH
      hf hu hg hug hyF (hΩW hy)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 (V.isOpen.mem_nhds hyV)
  set ρ' := min ρ 1
  have hρ' : 0 < ρ' := lt_min hρ one_pos
  -- On the bounded set `closure Ω ∩ V ∩ B(y, 1)` the Hölder fields are bounded.
  have hB : Bornology.IsBounded (closure (Ω : Set E) ∩ V ∩ ball y 1) :=
    isBounded_ball.subset inter_subset_right
  obtain ⟨MQ, hMQ⟩ := isBounded_iff_forall_norm_le.1
    ((hQ.mono inter_subset_left).isBounded_image hB)
  obtain ⟨MG, hMG⟩ := isBounded_iff_forall_norm_le.1
    ((hG.mono inter_subset_left).isBounded_image hB)
  have hTS : ∀ x ∈ ball y ρ' ∩ (Ω : Set E), x ∈ (Ω : Set E) ∩ V := fun x hx =>
    ⟨hx.2, hρV (ball_subset_ball (min_le_left _ _) hx.1)⟩
  have hTc : ∀ x ∈ ball y ρ' ∩ (Ω : Set E), x ∈ closure (Ω : Set E) ∩ V ∩ ball y 1 := fun x hx =>
    ⟨⟨subset_closure hx.2, (hTS x hx).2⟩, ball_subset_ball (min_le_right _ _) hx.1⟩
  have hD : ∀ x ∈ (Ω : Set E) ∩ ball y ρ', ‖fderiv ℝ g x‖ ≤ MQ.toNNReal := fun x hx => by
    rw [← norm_gradient_eq_norm_fderiv, hgQ (hTS x ⟨hx.2, hx.1⟩)]
    exact (hMQ _ (mem_image_of_mem _ (hTc x ⟨hx.2, hx.1⟩))).trans (Real.le_coe_toNNReal _)
  have hval := (norm_le_and_tendsto_of_mem_frontier hbdry u (hg.of_le one_le_two) hug hyF hρ' hD).1
  refine ⟨ball y ρ', ball_mem_nhds y hρ',
    ⟨CG, (hG.mono fun x hx => (hTc x hx).1).congr fun x hx => (hgG (hTS x hx)).symm⟩,
    max (MQ.toNNReal * ρ') (max (MQ.toNNReal : ℝ) MG), fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact (hval x ⟨hx.2, hx.1⟩).trans (le_max_left _ _)
  · exact (hD x ⟨hx.2, hx.1⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [hgG (hTS x hx)]
    exact (hMG _ (mem_image_of_mem _ (hTc x hx))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- **`C^{2,α}` regularity of the Dirichlet problem.** Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C^{2,α}` boundary. Let `a` be uniformly elliptic on an open set
`W ⊇ closure Ω`, with entries of class `C¹` on `W` whose first derivatives are `α`-Hölder near each
point of `W`, and let `f` be `α`-Hölder on `Ω`. If `u ∈ H¹₀(Ω)` is a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`, then `u` agrees almost everywhere on `Ω` with a function `g` which is
`C²` in `Ω` and tends to `0` at every point of `∂Ω`, whose value and first and second derivatives
are bounded on `Ω`, and whose second derivative is `α`-Hölder on `Ω`. -/
theorem exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary
    (hα : 0 < α) (hα1 : α < 1) (hb : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC2HolderBoundary α) {W : Opens E} (hΩW : closure (Ω : Set E) ⊆ W)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) W) (hell : UniformlyEllipticOn W a lam Lam)
    (hda : ∀ x ∈ W, ∃ ρ > 0, ∃ C : ℝ≥0, ∀ i j,
      HolderOnWith C α (fderiv ℝ fun y => a y i j) (ball x ρ))
    {f : E → ℝ} {K : ℝ≥0} (hf : HolderOnWith K α f Ω) {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) :
    ∃ g : E → ℝ, ContDiffOn ℝ 2 g Ω ∧ W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] g ∧
      (∀ z ∈ frontier (Ω : Set E), Tendsto g (𝓝[Ω] z) (𝓝 0)) ∧
      (∃ M : ℝ, ∀ x ∈ (Ω : Set E),
        ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ M) ∧
      ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 g) Ω := by
  -- Extend `f` to `closure Ω`, where it is bounded, hence square integrable on `Ω`. The weak
  -- equation only sees the values of `f` on `Ω`.
  obtain ⟨f', hf'f, hf'⟩ := hf.exists_eqOn_holderOnWith_closure hα
  have hu' : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 (u : W1p volume Ω 2)
      (v : W1p volume Ω 2) = ∫ x in Ω, f' x * W1p.value (v : W1p volume Ω 2) x := fun v => by
    rw [hu v]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => by rw [hf'f hx]
  have hc := hb.isCompact_closure
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (hf'.continuousOn hα)
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hf2 : MemLp f' 2 (volume.restrict Ω) :=
    MemLp.of_bound (((hf'.continuousOn hα).mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet) B ((ae_restrict_iff' Ω.isOpen.measurableSet).2
        (ae_of_all _ fun x hx => hB x (subset_closure hx)))
  -- The interior `C²` representative.
  have hΩW' : (Ω : Set E) ⊆ W := subset_closure.trans hΩW
  obtain ⟨g, hg, hug, hgK⟩ :=
    exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_contDiffOn hα hα1
      (hell.mono_set hΩW') (fun i j => (ha i j).mono hΩW') (fun x hx => hda x (hΩW' hx)) hf2
      (fun x hx => by
        obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.1 (Ω.isOpen.mem_nhds hx)
        exact ⟨r, hr, K, hf'.mono (hrΩ.trans subset_closure)⟩) hu'
  have hloc := fun y (hy : y ∈ closure (Ω : Set E)) =>
    exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_and_norm_le hα hα1 hbdry hΩW ha hell hda
      hf' hf2 hu' hg hug hgK hy
  refine ⟨g, hg, hug, fun z hz => ?_, ?_,
    hc.exists_holderOnWith_of_forall_mem_nhds_inter subset_closure fun y hy => ?_⟩
  · obtain ⟨T, hT, -, M, hM⟩ := hloc z (frontier_subset_closure hz)
    obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.1 hT
    exact (norm_le_and_tendsto_of_mem_frontier hbdry u (hg.of_le one_le_two) hug hz hρ
      (M := M.toNNReal) fun y hy =>
        ((hM y ⟨hρT hy.2, hy.1⟩).2.1).trans (Real.le_coe_toNNReal M)).2
  · -- The local bounds near the points of the compact `closure Ω` give one bound on `Ω`.
    obtain ⟨M, hM⟩ := hc.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
      (p := fun M x => x ∈ (Ω : Set E) →
        ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ M)
      (fun M M' hMM' x h hx => (h hx).imp (·.trans hMM') fun h => h.imp (·.trans hMM')
        (·.trans hMM')) fun y hy => by
        obtain ⟨T, hT, -, M, hM⟩ := hloc y hy
        exact ⟨M, eventually_nhdsWithin_of_eventually_nhds
          (Filter.eventually_of_mem hT fun x hxT hx => hM x ⟨hxT, hx⟩)⟩
    exact ⟨M, fun y hy => hM y (subset_closure hy) hy⟩
  · obtain ⟨T, hT, hL, -⟩ := hloc y hy
    exact ⟨T, hT, hL⟩

/-- **The weak solution of the Dirichlet problem lies in `C^{2,α}(Ω)`.** In the setting of
`exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary`, the weak
solution `u ∈ H¹₀(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` agrees almost everywhere on `Ω` with an element of
`C^{2,α}(Ω)` that vanishes on `∂Ω`. -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_hasC2HolderBoundary
    (hα : 0 < α) (hα1 : α < 1) (hb : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC2HolderBoundary α) {W : Opens E} (hΩW : closure (Ω : Set E) ⊆ W)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) W) (hell : UniformlyEllipticOn W a lam Lam)
    (hda : ∀ x ∈ W, ∃ ρ > 0, ∃ C : ℝ≥0, ∀ i j,
      HolderOnWith C α (fderiv ℝ fun y => a y i j) (ball x ρ))
    {f : E → ℝ} {K : ℝ≥0} (hf : HolderOnWith K α f Ω) {u : W1p0 volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) :
    ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend := by
  obtain ⟨g, hg, hug, hg0, ⟨M, hM⟩, L, hL⟩ :=
    exists_contDiffOn_two_ae_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary hα hα1 hb
      hbdry hΩW ha hell hda hf hu
  have hbdd (i : ℕ) (hi : i ≤ 2) : ∃ C, ∀ x : Ω, ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ C := by
    refine ⟨M, fun x => ?_⟩
    interval_cases i
    · rw [_root_.norm_iteratedFDeriv_zero]
      exact (hM x x.property).1
    · rw [_root_.norm_iteratedFDeriv_one]
      exact (hM x x.property).2.1
    · exact (hM x x.property).2.2
  set v := CkHolderSpaceOn.ofContDiffOn g hg hbdd ⟨L, HolderWith.restrict_iff.2 hL⟩
  have hv (y : E) (hy : y ∈ (Ω : Set E)) : v.extend y = g y := by
    rw [v.extend_apply_of_mem hy]
    exact CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ ⟨y, hy⟩
  refine ⟨v, CkHolderSpaceOn.mem_vanishingOnFrontierSubmodule_iff.2 fun x hx =>
    (hg0 x hx).congr' ?_, hug.trans ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using (hv y hy).symm
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy using (hv y hy).symm

end PDE

end TauCeti
