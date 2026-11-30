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
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Perron.ExteriorCone
import TauCeti.Analysis.PDE.Perron.Poisson
import TauCeti.Analysis.PDE.Regularity.Boundary.CurvedSecondDerivatives
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Chain
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Topology.MetricSpace.Holder

/-!
# Kellogg's theorem on a domain with `C^{2,α}` boundary

Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`). This file proves Kellogg's theorem on `Ω`: for every `α`-Hölder `f`
on `Ω`, the Dirichlet problem `Δu = f` in `Ω`, `u = 0` on `∂Ω`, has a solution in `C^{2,α}(Ω)`.
In the language of the method of continuity, the Laplacian maps the elements of `C^{2,α}(Ω)`
vanishing on `∂Ω` onto `C^{0,α}(Ω)` (`TauCeti.CkHolderSpaceOn.surjective_laplacianL_comp_subtypeL`).
This is the input from which the method of continuity solves the Dirichlet problem in `C^{2,α}`
for every uniformly elliptic operator with Hölder coefficients and `c ≤ 0`
(Gilbarg–Trudinger, Theorems 6.8 and 6.14).

## The argument

* **A classical solution.** A domain with `C^{2,α}` boundary is a Lipschitz domain, so every
  boundary point admits a barrier (`Set.IsLipschitzDomain.exists_isBarrier`) and Perron's method
  gives `v`, `C²` in `Ω`, continuous on `closure Ω`, zero on `∂Ω`, with `Δv = f` in `Ω`
  (`TauCeti.PDE.exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier`).
* **A weak solution.** Such a `v` represents a weak solution `u ∈ H¹₀(Ω)` of `-Δu = -f`
  (`TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn`).
* **Regularity up to the boundary.** At a frontier point, the shear flattening the boundary graph
  (`Set.HasC2HolderBoundary.exists_isChangeOfVariables_halfSpace`) carries the Sobolev form of
  `C^{2,α}` regularity up to a flat boundary to `Ω`: near the point, the weak gradient and the weak
  Hessian of `u` agree almost everywhere with fields that are `α`-Hölder on `closure Ω` (in the
  `TauCeti.PDE` namespace,
  `exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables`).
  Weak derivatives of the `C²` function `v` are its classical ones, and continuous functions that
  agree almost everywhere on an open set agree there, so `Dv` and `D²v` are `α`-Hölder near the
  point. In the interior this is the interior Schauder regularity of `Δv = f`.
* **Assembly.** These local Hölder bounds near the points of the compact set `closure Ω` patch to
  Hölder bounds on `Ω` (`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`), which also bound
  `Dv` and `D²v`; so `v` is an element of `C^{2,α}(Ω)` vanishing on `∂Ω`.

The Sobolev regularity theory supplies the boundary regularity here, where the classical proof
transports Hölder estimates at a flat boundary to the domain (Gilbarg–Trudinger, Lemma 6.18).

## Main declarations

* `TauCeti.PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_inter_of_laplacian_of_continuousOn`:
  `C^{2,α}` regularity up to `∂Ω` for `v` which is `C²` in `Ω`, continuous on `closure Ω` and zero
  on `∂Ω`, with `Δv` locally `α`-Hölder: near each point of `closure Ω`, `Dv` and `D²v` are
  `α`-Hölder on `Ω`.
* `TauCeti.PDE.exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two`: for `α`-Hölder
  `f` on `Ω`, the solution of `Δv = f` in `Ω` vanishing on `∂Ω` has `α`-Hölder first and second
  derivatives on `Ω`.
* `TauCeti.CkHolderSpaceOn.surjective_laplacianL_comp_subtypeL`: Kellogg's theorem on `Ω`, in
  `C^{2,α}(Ω)`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.14 and Lemma 6.18 (the Dirichlet problem in `C^{2,α}` on a `C^{2,α}` domain).
* O. D. Kellogg, *On the derivatives of harmonic functions on the boundary*, Trans. Amer. Math.
  Soc. 33 (1931), 486–510.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **First and second derivatives near a boundary point.** Let `Ω` have `C^{2,α}` boundary, let
`f ∈ L²(Ω)` be `α`-Hölder on `closure Ω` near each of its points, and let `u ∈ H¹₀(Ω)` solve
`-Δu = f` weakly. If `u` agrees almost everywhere on `Ω` with a function `v` that is `C²` on `Ω`,
then near each frontier point `z` the first and second derivatives of `v` are `α`-Hölder on
`Ω`. -/
private theorem exists_mem_nhds_holderOnWith_iteratedFDeriv_inter_of_mem_frontier
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Opens E}
    (hbdry : (Ω : Set E).HasC2HolderBoundary α) {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set E)))
    (hfH : ∀ x ∈ closure (Ω : Set E), ∃ ρ > 0, ∃ C : ℝ≥0,
      HolderOnWith C α f (ball x ρ ∩ closure Ω))
    {u : W1p0 volume Ω 2}
    (hu : ∀ w : W1p0 volume Ω 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2) (w : W1p volume Ω 2) =
        ∫ x in Ω, f x * W1p.value (w : W1p volume Ω 2) x)
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (huv : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set E)] v)
    {z : E} (hz : z ∈ frontier (Ω : Set E)) :
    ∃ T ∈ 𝓝 z, ∀ k ≤ 1, ∃ C : ℝ≥0,
      HolderOnWith C α (iteratedFDeriv ℝ (k + 1) v) (T ∩ Ω) := by
  obtain ⟨U', U, Φ, Ψ, L, K, ν, hΦ, hΨ, hΨΦ, hΦΨ, -, hT, hν, himage, hfr, hzU⟩ :=
    hbdry.exists_isChangeOfVariables_halfSpace hz
  obtain ⟨y₀, ⟨hy₀ν, hy₀⟩, rfl⟩ : z ∈ Φ '' ({y | ⟪y, ν⟫_ℝ = 0} ∩ U') := hfr ▸ ⟨hz, hzU⟩
  -- The Sobolev form of `C^{2,α}` regularity up to the boundary near `Φ y₀`, for `a = 1`.
  obtain ⟨V, hzV, w, hw, ⟨Q, ⟨CQ, hQ⟩, hQae⟩, G, ⟨CG, hG⟩, hGae⟩ :=
    exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables
      hα hα1 (W := ⊤) (a := fun _ => 1) hΦ hΨ hΨΦ hΦΨ
      (ne_zero_of_norm_ne_zero (hν ▸ one_ne_zero)) himage hT hy₀ hy₀ν trivial
      (fun _ _ => contDiffOn_const) (uniformlyEllipticOn_const_one_one _)
      (fun _ _ => ⟨1, one_pos, 0, fun _ _ _ _ _ _ => by simp⟩) hf (fun x hx => hfH x hx.2) hu
      fun _ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc u.property
  have hSΩ : Ω ⊓ V ≤ Ω := inf_le_left
  have hvS : ContDiffOn ℝ 2 v (Ω ⊓ V : Opens E) := hv.mono inter_subset_left
  -- The value of `w` is `v` almost everywhere on `Ω ∩ V`.
  have hwv : Wkp.value 2 w =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)] v := by
    rw [← Wkp.value_lowerOrder_one, hw]
    exact (W1p.value_restrictL_ae hSΩ _).trans (ae_restrict_of_ae_restrict_of_subset hSΩ huv)
  -- The weak gradient and the weak Hessian of `w` are the classical ones of `v`.
  obtain ⟨D, hD0, hD1, -, -, hDw⟩ := Wkp.exists_iteratedGradient_chain 1 w
  have hDv := ae_eq_iteratedGradientChain_of_contDiffOn 1 hvS hwv hD0 hD1
  have hgrad : W1p.gradient (Wkp.lowerOrder 1 w) =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)]
      iteratedGradientChain v 0 := by
    rw [iteratedGradientChain_zero]
    exact W1p.gradient_ae_eq_of_contDiffOn _ (hvS.of_le one_le_two)
      ((Wkp.value_lowerOrder_one w).symm ▸ hwv)
  have hcont (k : ℕ) (hk : k ≤ 1) :
      ContinuousOn (iteratedGradientChain v k) (Ω ⊓ V : Opens E) := fun x hx =>
    (contDiffAt_iteratedGradientChain (m := 0) (hvS.contDiffAt ((Ω ⊓ V).isOpen.mem_nhds hx)) k
      (by exact_mod_cast (by omega : 0 + k + 1 ≤ 2))).continuousAt.continuousWithinAt
  -- Continuous functions agreeing almost everywhere on the open set `Ω ∩ V` agree there, so the
  -- gradient and Hessian fields of `v` are the Hölder fields `Q` and `G` on `Ω ∩ V`.
  have hSV : ((Ω ⊓ V : Opens E) : Set E) ⊆ closure (Ω : Set E) ∩ V :=
    fun x hx => ⟨subset_closure hx.1, hx.2⟩
  have hchain (k : ℕ) (hk : k ≤ 1) :
      ∃ C : ℝ≥0, HolderOnWith C α (iteratedGradientChain v k) (Ω ⊓ V : Opens E) := by
    interval_cases k
    · exact ⟨CQ, (hQ.mono hSV).congr (Measure.eqOn_open_of_ae_eq (hQae.symm.trans hgrad)
        (Ω ⊓ V).isOpen ((hQ.continuousOn hα).mono hSV) (hcont 0 zero_le_one))⟩
    · exact ⟨CG, (hG.mono hSV).congr (Measure.eqOn_open_of_ae_eq
        ((hGae.symm.trans hDw.symm).trans (hDv 1 le_rfl)) (Ω ⊓ V).isOpen
        ((hG.continuousOn hα).mono hSV) (hcont 1 le_rfl))⟩
  refine ⟨V, V.isOpen.mem_nhds hzV, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hchain k hk
  -- The `k`-th iterated-gradient field is an isometric copy of the `(k + 1)`-st derivative.
  exact ⟨C, (((IteratedGradient.toContinuousMultilinearMapₗᵢ E k).isometry.comp_holderOnWith
    hC).congr fun x _ => IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain v k
      x).mono fun x hx => ⟨hx.2, hx.1⟩⟩

/-- **`C^{2,α}` regularity up to the boundary for solutions continuous up to it.** Let `0 < α < 1`,
let `Ω ⊆ ℝ^{n+1}` be bounded with `C^{2,α}` boundary, and let `v` be `C²` in `Ω`, continuous on
`closure Ω` and zero on `∂Ω`, such that `Δv` is `α`-Hölder in `Ω` near each point of `closure Ω`.
Then so are the first and second derivatives of `v`: every point `x` of `closure Ω` has a
neighbourhood `T` such that `D^{k+1}v` is `α`-Hölder on `T ∩ Ω` for `k ≤ 1`. Nothing is assumed of
the derivatives of `v` at `∂Ω` (Gilbarg–Trudinger, Lemma 6.18). -/
theorem exists_mem_nhds_holderOnWith_iteratedFDeriv_inter_of_laplacian_of_continuousOn
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set E} (hbdry : Ω.HasC2HolderBoundary α)
    (hb : Bornology.IsBounded Ω) {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hvc : ContinuousOn v (closure Ω)) (hv0 : EqOn v 0 (frontier Ω))
    (hΔ : ∀ y ∈ closure Ω, ∃ T ∈ 𝓝 y, ∃ K : ℝ≥0, HolderOnWith K α (Δ v) (T ∩ Ω))
    {k : ℕ} (hk : k ≤ 1) {x : E} (hx : x ∈ closure Ω) :
    ∃ T ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ (k + 1) v) (T ∩ Ω) := by
  have hΩ := hbdry.isOpen
  have hΩm := hΩ.measurableSet
  -- The local Hölder bounds on `f = Δv` near the points of the compact `closure Ω` patch together.
  set f := Δ v
  obtain ⟨K, hf⟩ := hb.isCompact_closure.exists_holderOnWith_of_forall_mem_nhds_inter
    subset_closure hΔ
  by_cases hxΩ : x ∈ Ω
  · -- In the interior: `v` is `C²`, and `D²v` is locally Hölder.
    interval_cases k
    · obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hxΩ)
      obtain ⟨C, hC⟩ := hv.exists_holderOnWith_iteratedFDeriv (k := 1) hΩ hα1.le
        (isCompact_closedBall x r) hrΩ
      exact ⟨closedBall x r, closedBall_mem_nhds x hr, C, hC.mono inter_subset_left⟩
    · obtain ⟨T, hT, C, hC⟩ := exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian hα1 hΩ
        hv (fun y hy => ⟨Ω, hΩ.mem_nhds hy, K, hf⟩) hxΩ
      exact ⟨T, hT, C, hC.mono inter_subset_left⟩
  -- At the boundary: `v` represents the weak solution `u ∈ H¹₀(Ω)` of `-Δu = -f`, which is
  -- regular up to the boundary. The datum `-f` extends to a Hölder function `-g` on `closure Ω`.
  obtain ⟨g, hgf, hg⟩ := hf.exists_eqOn_holderOnWith_closure hα
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hf.isBounded_image hb)
  have hf2 : MemLp f 2 (volume.restrict Ω) :=
    MemLp.of_bound ((hf.continuousOn hα).aestronglyMeasurable hΩm) M
      ((ae_restrict_iff' hΩm).2 (ae_of_all _ fun x hx => hM _ (mem_image_of_mem f hx)))
  have hgf' : (fun x => -g x) =ᵐ[volume.restrict Ω] fun x => -f x :=
    (ae_restrict_iff' hΩm).2 (ae_of_all _ fun x hx => congrArg Neg.neg (hgf hx))
  let O : Opens E := ⟨Ω, hΩ⟩
  obtain ⟨u, huv, hu⟩ := exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn (Omega := O)
    (mu := volume) hb hv hvc hv0 hf2
  have hu' (z : W1p0 volume O 2) :
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume O 2) (z : W1p volume O 2) =
        ∫ x in O, -g x * W1p.value (z : W1p volume O 2) x := by
    refine ((isWeakSolutionDirichlet_iff _ _).1 hu z).trans (integral_congr_ae ?_)
    filter_upwards [hf2.neg.coeFn_toLp, hgf'] with x h1 h3
    rw [h1, Pi.neg_apply, show -g x = -f x from h3]
  obtain ⟨T, hT, hTC⟩ := exists_mem_nhds_holderOnWith_iteratedFDeriv_inter_of_mem_frontier hα
    hα1 (Ω := O) hbdry (hf2.neg.ae_eq hgf'.symm)
    (fun _ _ => ⟨1, one_pos, K, hg.neg.mono inter_subset_right⟩) hu' hv huv
    ⟨hx, by rwa [O.isOpen.interior_eq]⟩
  exact ⟨T, hT, hTC k hk⟩

/-- **Kellogg's theorem on a domain with `C^{2,α}` boundary, for functions.** Let `0 < α < 1`, let
`Ω ⊆ ℝ^{n+1}` be bounded with `C^{2,α}` boundary, and let `f` be `α`-Hölder on `Ω`. Then the
Dirichlet problem `Δv = f` in `Ω`, `v = 0` on `∂Ω`, has a solution `v` which is `C²` in `Ω` and
continuous on its closure, and whose first and second derivatives are `α`-Hölder on all of `Ω`. -/
theorem exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {Ω : Set E} (hbdry : Ω.HasC2HolderBoundary α)
    (hb : Bornology.IsBounded Ω) {f : E → ℝ} {K : ℝ≥0} (hf : HolderOnWith K α f Ω) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v Ω ∧ ContinuousOn v (closure Ω) ∧
      (∀ y ∈ frontier Ω, v y = 0) ∧ (∀ y ∈ Ω, Δ v y = f y) ∧
      (∃ L : ℝ≥0, HolderOnWith L α (fderiv ℝ v) Ω) ∧
      ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 v) Ω := by
  have hΩ := hbdry.isOpen
  -- Perron's method, since every boundary point of the Lipschitz domain `Ω` admits a barrier.
  have hL := hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n) (by simp)
  obtain ⟨v, hv, hvc, hΔ, hv0, -⟩ :=
    exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier hα hα1 hΩ hb
      (fun _ hξ => hL.exists_isBarrier hξ) (hf.isBounded_image hb)
      (fun y hy => ⟨Ω, hΩ.mem_nhds hy, K, hf⟩) (g := 0) continuousOn_const
  have hΔf (y : E) (_ : y ∈ closure Ω) :
      ∃ T ∈ 𝓝 y, ∃ L : ℝ≥0, HolderOnWith L α (Δ v) (T ∩ Ω) :=
    ⟨univ, univ_mem, K, by rw [univ_inter]; exact hf.congr fun z hz => (hΔ z hz).symm⟩
  -- The local Hölder bounds near the points of the compact set `closure Ω` patch together.
  obtain ⟨L₁, hL₁⟩ := hb.isCompact_closure.exists_holderOnWith_of_forall_mem_nhds_inter
    subset_closure fun x hx =>
      exists_mem_nhds_holderOnWith_iteratedFDeriv_inter_of_laplacian_of_continuousOn hα hα1 hbdry hb
        hv hvc hv0 hΔf zero_le_one hx
  obtain ⟨L₂, hL₂⟩ := hb.isCompact_closure.exists_holderOnWith_of_forall_mem_nhds_inter
    subset_closure fun x hx =>
      exists_mem_nhds_holderOnWith_iteratedFDeriv_inter_of_laplacian_of_continuousOn hα hα1 hbdry hb
        hv hvc hv0 hΔf le_rfl hx
  exact ⟨v, hv, hvc, fun y hy => hv0 hy, hΔ, ⟨L₁, holderOnWith_iteratedFDeriv_one_iff.1 hL₁⟩, L₂,
    hL₂⟩

end PDE

namespace CkHolderSpaceOn

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Kellogg's theorem.** Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with
`C^{2,α}` boundary. Then the Laplacian maps the elements of `C^{2,α}(Ω)` vanishing on `∂Ω` onto
`C^{0,α}(Ω)`: the Dirichlet problem `Δu = f` in `Ω`, `u = 0` on `∂Ω`, has a solution
`u ∈ C^{2,α}(Ω)` for every `f ∈ C^{0,α}(Ω)`. -/
theorem surjective_laplacianL_comp_subtypeL {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens E} (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    (hb : Bornology.IsBounded (Ω : Set E)) :
    Function.Surjective
      (laplacianL α Ω ℝ ∘L (vanishingOnFrontierSubmodule 2 α Ω ℝ).subtypeL) := by
  intro f
  obtain ⟨g, hgf, hgH, -⟩ := f.exists_holderOnWith_closure_and_norm_le hα
  obtain ⟨v, hv, hvc, hv0, hΔv, ⟨L₁, hL₁⟩, L₂, hL₂⟩ :=
    PDE.exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two hα hα1 hbdry hb
      (hgH.mono subset_closure)
  -- Bounds for `v` and its first two derivatives on `Ω`.
  obtain ⟨M₀, hM₀⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hvc
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 (hL₁.isBounded_image hb)
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 (hL₂.isBounded_image hb)
  have hbdd (i : ℕ) (hi : i ≤ 2) : ∃ C, ∀ x : Ω, ‖_root_.iteratedFDeriv ℝ i v x‖ ≤ C := by
    interval_cases i
    · exact ⟨M₀, fun x ↦ by
        rw [_root_.norm_iteratedFDeriv_zero]
        exact hM₀ x (subset_closure x.property)⟩
    · exact ⟨M₁, fun x ↦ by
        rw [_root_.norm_iteratedFDeriv_one]
        exact hM₁ _ (mem_image_of_mem _ x.property)⟩
    · exact ⟨M₂, fun x ↦ hM₂ _ (mem_image_of_mem _ x.property)⟩
  set u := ofContDiffOn v hv hbdd ⟨L₂, HolderWith.restrict_iff.2 hL₂⟩
  have hu (y : E) (hy : y ∈ (Ω : Set E)) : u.extend y = v y := by
    rw [u.extend_apply_of_mem hy]
    exact ofContDiffOn_apply _ _ _ _ ⟨y, hy⟩
  -- `u` vanishes on `∂Ω`, since `v` is continuous up to the boundary and zero there.
  have huX : u ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ := by
    refine (mem_vanishingOnFrontierSubmodule_iff).2 fun x hx ↦ ?_
    have hxc := hvc x (frontier_subset_closure hx)
    rw [ContinuousWithinAt, hv0 x hx] at hxc
    refine (hxc.mono_left (nhdsWithin_mono x subset_closure)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (hu y hy).symm
  refine ⟨⟨u, huX⟩, HolderSpace.ext fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [laplacianL_apply u x (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds x.property) hu),
    hΔv x x.property, hgf]

end CkHolderSpaceOn

end TauCeti
