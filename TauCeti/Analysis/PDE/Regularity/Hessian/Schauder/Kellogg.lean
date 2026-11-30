/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
public import TauCeti.Analysis.Holder.OpenSet.Frontier
public import TauCeti.Analysis.Holder.OpenSet.Laplacian
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.Classical
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.LipschitzRepresentative
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Topology.MetricSpace.Holder

/-!
# Kellogg's theorem on domains with `C^{2,α}` boundary

Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`). This file proves Kellogg's theorem on `Ω`: for every `α`-Hölder `f`
on `Ω`, the Dirichlet problem `Δu = f` in `Ω`, `u = 0` on `∂Ω`, has a solution in `C^{2,α}(Ω)`.
In the language of the method of continuity, the Laplacian maps the elements of `C^{2,α}(Ω)`
vanishing on `∂Ω` onto `C^{0,α}(Ω)` (`TauCeti.CkHolderSpaceOn.surjective_laplacianL_comp_subtypeL`).
This is the hypothesis under which the method of continuity solves the Dirichlet problem in
`C^{2,α}(Ω)` for every uniformly elliptic operator with Hölder coefficients and `c ≤ 0`
(Gilbarg–Trudinger, Theorem 6.14).

## The argument

The solution is the weak one, made classical by regularity theory for divergence-form equations.

* **The weak solution.** By the Lax–Milgram theorem there is `u ∈ H¹₀(Ω)` with `-Δu = -f` weakly
  (`TauCeti.PDE.exists_energyFormH1_eq_integral_of_subset_ball`).
* **Interior regularity.** `u` agrees almost everywhere with a function `v` that is `C²` in `Ω`
  with `Δv = f` there
  (`TauCeti.PDE.exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith`), and
  `D²v` is `α`-Hölder near every point of `Ω`
  (`TauCeti.PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian`).
* **Regularity up to the boundary.** Classical `C^{2,α}` regularity up to a `C^{2,α}` boundary,
  proved in `TauCeti.Analysis.PDE.Regularity.Boundary.Curved.Classical` for every divergence-form
  operator with `C^{1,α}` coefficients, makes `Dv` and `D²v` `α`-Hölder near each frontier point
  (in the `TauCeti.PDE` namespace,
  `exists_mem_nhds_holderOnWith_fderiv_and_iteratedFDeriv_two_inter_of_hasC2HolderBoundary`).
* **Boundary values.** Once `Dv` is bounded, `v` is Lipschitz near each frontier point `z` and
  tends to `0` at `z`, since `z` is a limit of points outside `closure Ω`
  (`TauCeti.W1p0.lipschitzOnWith_and_tendsto_of_contDiffOn`). Taking `v = 0` outside `Ω`, `v` is
  then continuous on `closure Ω`.
* **Assembly.** The local Hölder bounds near the points of the compact set `closure Ω` patch to
  Hölder bounds on `Ω` (`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`), first for
  `D²v`, then for `Dv`, then for `v`, and these bound `v` and its derivatives on `Ω`.

## Main declarations

* `exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary`, in
  the `TauCeti.PDE` namespace: Kellogg's theorem for functions.
* `TauCeti.CkHolderSpaceOn.surjective_laplacianL_comp_subtypeL`: Kellogg's theorem in
  `C^{2,α}(Ω)`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.14 (the Dirichlet problem in `C^{2,α}`) and Lemma 6.18 (regularity up to a `C^{2,α}`
  boundary portion).
* O. D. Kellogg, *On the derivatives of harmonic functions on the boundary*, Trans. Amer. Math.
  Soc. 33 (1931), 486–510.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- A field with bounded image on `s` is bounded on `s` by a constant in `ℝ≥0`. -/
private theorem exists_forall_norm_le_of_isBounded_image {X F : Type*} [SeminormedAddCommGroup F]
    {s : Set X} {w : X → F} (h : Bornology.IsBounded (w '' s)) :
    ∃ M : ℝ≥0, ∀ x ∈ s, ‖w x‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.exists_norm_le
  exact ⟨M.toNNReal, fun x hx => (hM _ (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal _)⟩

/-- The weak solution `u ∈ H¹₀(Ω)` of `Δu = f` on a bounded open set `Ω`, for `f` that is
`α`-Hölder on `closure Ω`, together with a `C²` representative `v` in `Ω`, which solves `Δv = f`
there and vanishes outside `Ω`. The weak equation is recorded as `-Δu = -f` against `H¹₀(Ω)`. -/
private theorem exists_w1p0_contDiffOn_laplacian_eq {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens E} (hb : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} {K : ℝ≥0}
    (hf : HolderOnWith K α f (closure Ω)) :
    ∃ (u : W1p0 volume Ω 2) (v : E → ℝ), MemLp (fun x => -f x) 2 (volume.restrict Ω) ∧
      (∀ w : W1p0 volume Ω 2, energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2)
        (w : W1p volume Ω 2) = ∫ x in Ω, -f x * W1p.value (w : W1p volume Ω 2) x) ∧
      ContDiffOn ℝ 2 v Ω ∧ W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v ∧
      (∀ x ∈ (Ω : Set E), Δ v x = f x) ∧ EqOn v 0 (Ω : Set E)ᶜ := by
  classical
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (hf.isBounded_image hb.closure)
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hfH : HolderOnWith K α (fun x => -f x) (closure (Ω : Set E)) := hf.neg
  have hmem : MemLp (fun x => -f x) 2 (volume.restrict (Ω : Set E)) :=
    MemLp.of_bound (((hfH.continuousOn hα).mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet) B (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => by
        rw [norm_neg]
        exact hB _ (mem_image_of_mem _ (subset_closure hx)))
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  obtain ⟨u, hu'⟩ := exists_energyFormH1_eq_integral_of_subset_ball hR hmem
  obtain ⟨v, hv, hvu, hΔv⟩ :=
    exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith hα hα1 hmem
      (fun x hx => ⟨Ω, Ω.isOpen.mem_nhds hx, K, hfH.mono subset_closure⟩) hu'
  -- Redefine the representative to be `0` outside `Ω`.
  have hvΩ : EqOn ((Ω : Set E).piecewise v 0) v Ω := fun x hx => piecewise_eq_of_mem _ _ _ hx
  refine ⟨u, (Ω : Set E).piecewise v 0, hmem, hu', hv.congr hvΩ,
    hvu.trans (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => (hvΩ hx).symm),
    fun x hx => ?_, fun x hx => piecewise_eq_of_notMem _ _ _ hx⟩
  rw [(laplacian_congr_nhds (eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) hvΩ)).self_of_nhds]
  exact neg_inj.1 (hΔv x hx)

/-- For a `C²` representative `v` of the weak solution of `Δu = f` on a bounded domain with
`C^{2,α}` boundary, `Dv` and `D²v` are bounded on `Ω` and `D²v` is `α`-Hölder there: the local
bounds near the points of `closure Ω`, from interior regularity and from regularity up to the
boundary, patch over the compact set `closure Ω`. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_and_norm_le {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {Ω : Opens E} (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    (hb : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} {K : ℝ≥0}
    (hf : HolderOnWith K α f (closure Ω)) (hmem : MemLp (fun x => -f x) 2 (volume.restrict Ω))
    {u : W1p0 volume Ω 2}
    (hu : ∀ w : W1p0 volume Ω 2, energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2)
      (w : W1p volume Ω 2) = ∫ x in Ω, -f x * W1p.value (w : W1p volume Ω 2) x)
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hvu : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v)
    (hΔ : ∀ x ∈ (Ω : Set E), Δ v x = f x) :
    ∃ C M : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ 2 v) Ω ∧
      ∀ x ∈ (Ω : Set E), ‖fderiv ℝ v x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ M := by
  have hkc : IsCompact (closure (Ω : Set E)) := hb.isCompact_closure
  have hclos (x : E) (hx : x ∈ closure (Ω : Set E)) :
      x ∈ (Ω : Set E) ∨ x ∈ frontier (Ω : Set E) := by
    rwa [closure_eq_self_union_frontier] at hx
  -- Regularity up to the boundary, with the identity matrix as coefficient.
  have hbd (z : E) (hz : z ∈ frontier (Ω : Set E)) : ∃ T ∈ 𝓝 z, ∃ K' : ℝ≥0,
      HolderOnWith K' α (fderiv ℝ v) (T ∩ Ω) ∧
        HolderOnWith K' α (iteratedFDeriv ℝ 2 v) (T ∩ Ω) := by
    refine exists_mem_nhds_holderOnWith_fderiv_and_iteratedFDeriv_two_inter_of_hasC2HolderBoundary
      hα hα1 (W := ⊤) hbdry (a := fun _ => 1) (fun _ _ => contDiffOn_const)
      (uniformlyEllipticOn_const_one_one _) (fun _ _ => ⟨1, one_pos, 0, fun i j => ?_⟩) hmem
      (fun _ _ => ⟨1, one_pos, K, hf.neg.mono inter_subset_right⟩) hu
      (fun _ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc u.property)
      hv hvu hz (by simp)
    exact (HolderOnWith.of_dist_le (f := fun _ : E => (0 : E →L[ℝ] ℝ)) fun _ _ _ _ => by
      simp).congr fun y _ => (congrFun (fderiv_const _) y).symm
  -- `D²v` is `α`-Hölder on `Ω`, hence bounded there.
  obtain ⟨C₂, hC₂⟩ := hkc.exists_holderOnWith_of_forall_mem_nhds_inter subset_closure fun x hx => by
    rcases hclos x hx with hxΩ | hxF
    · obtain ⟨T, hT, C, hC⟩ := exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian hα1
        Ω.isOpen hv (fun y hy => ⟨Ω, Ω.isOpen.mem_nhds hy, K,
          (hf.mono subset_closure).congr fun z hz => (hΔ z hz).symm⟩) hxΩ
      exact ⟨T, hT, C, hC.mono inter_subset_left⟩
    · obtain ⟨T, hT, C, -, hC⟩ := hbd x hxF
      exact ⟨T, hT, C, hC⟩
  obtain ⟨M₂, hM₂⟩ := exists_forall_norm_le_of_isBounded_image (hC₂.isBounded_image hb)
  -- `Dv` is `α`-Hölder on `Ω`, inside `Ω` by the mean value inequality on balls.
  obtain ⟨C₁, hC₁⟩ := hkc.exists_holderOnWith_of_forall_mem_nhds_inter subset_closure fun x hx => by
    rcases hclos x hx with hxΩ | hxF
    · obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
      exact ⟨ball x r, ball_mem_nhds x hr, _,
        ((convex_ball x r).holderOnWith_fderiv_of_norm_iteratedFDeriv_two_le hα1.le subset_rfl
          (fun y hy => hv.contDiffAt (Ω.isOpen.mem_nhds (hrΩ hy))) (N := M₂)
          fun y hy => hM₂ y (hrΩ hy)).mono inter_subset_left⟩
    · obtain ⟨T, hT, C, hC, -⟩ := hbd x hxF
      exact ⟨T, hT, C, hC⟩
  obtain ⟨M₁, hM₁⟩ := exists_forall_norm_le_of_isBounded_image (hC₁.isBounded_image hb)
  exact ⟨C₂, max M₁ M₂, hC₂, fun x hx => ⟨(hM₁ x hx).trans (NNReal.coe_le_coe.2 (le_max_left _ _)),
    (hM₂ x hx).trans (NNReal.coe_le_coe.2 (le_max_right _ _))⟩⟩

/-- **Kellogg's theorem for functions.** Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set
with `C^{2,α}` boundary and let `f` be `α`-Hölder on `Ω`. Then the Dirichlet problem `Δv = f` in
`Ω`, `v = 0` on `∂Ω`, has a solution `v` which is `C²` in `Ω` and continuous on `closure Ω`, whose
derivatives of order at most two are bounded on `Ω`, and whose second derivative is `α`-Hölder on
`Ω`. -/
theorem exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Opens E}
    (hbdry : (Ω : Set E).HasC2HolderBoundary α) (hb : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} {K : ℝ≥0} (hf : HolderOnWith K α f Ω) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v Ω ∧ (∀ x ∈ (Ω : Set E), Δ v x = f x) ∧
      ContinuousOn v (closure Ω) ∧ EqOn v 0 (frontier Ω) ∧
      ∃ C : ℝ≥0, (∀ i ≤ 2, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ i v x‖ ≤ C) ∧
        HolderOnWith C α (iteratedFDeriv ℝ 2 v) Ω := by
  -- The weak solution, its `C²` representative `v`, and the bounds on `Dv` and `D²v`.
  obtain ⟨f', hff', hf'⟩ := hf.exists_eqOn_holderOnWith_closure hα
  obtain ⟨u, v, hmem, hu, hv, hvu, hΔ, hv0⟩ := exists_w1p0_contDiffOn_laplacian_eq hα hα1 hb hf'
  obtain ⟨C₂, M, hC₂, hM⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_and_norm_le hα hα1 hbdry hb hf' hmem hu hv hvu hΔ
  -- Frontier points are limits of points outside `closure Ω`, which is a Lipschitz domain, so near
  -- them `v` is Lipschitz, bounded by `M` and tends to `0`.
  have hLip : (Ω : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hfr (z : E) (hz : z ∈ frontier (Ω : Set E)) :=
    W1p0.lipschitzOnWith_and_tendsto_of_contDiffOn isClosed_closure subset_closure u (by
        rw [hLip.closure_compl_closure]
        exact fun h => hz.2 (by rwa [Ω.isOpen.interior_eq])) one_pos
      ((hv.of_le one_le_two).mono inter_subset_left)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hvu) fun x hx => (hM x hx.1).1
  have hvF : EqOn v 0 (frontier (Ω : Set E)) := fun z hz => hv0 (Ω.isOpen.frontier_eq ▸ hz).2
  -- `v` vanishes outside `Ω` and tends to `0` at its frontier, so it is continuous on `closure Ω`.
  have hvc : ContinuousOn v (closure Ω) := fun x hx => by
    rcases (closure_eq_self_union_frontier (Ω : Set E) ▸ hx : x ∈ (Ω : Set E) ∪ _) with hxΩ | hxF
    · exact (hv.continuousOn.continuousAt (Ω.isOpen.mem_nhds hxΩ)).continuousWithinAt
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hvF hxF, ← nhdsWithin_univ, ← union_compl_self (Ω : Set E), nhdsWithin_union,
      nhdsWithin_restrict _ (mem_ball_self one_pos) isOpen_ball]
    exact (hfr x hxF).2.2.sup (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun y hy => (hv0 hy).symm))
  -- `v` is `α`-Hölder on `Ω`, inside `Ω` by the mean value inequality on balls, hence bounded.
  obtain ⟨C₀, hC₀⟩ := hb.isCompact_closure.exists_holderOnWith_of_forall_mem_nhds_inter
    subset_closure fun x hx => by
      rw [closure_eq_self_union_frontier] at hx
      rcases hx with hxΩ | hxF
      · obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
        exact ⟨ball x r, ball_mem_nhds x hr, _,
          ((convex_ball x r).holderOnWith_of_norm_fderiv_le hα1.le subset_rfl
            (fun y hy => (hv.differentiableOn (by norm_num)).differentiableAt
              (Ω.isOpen.mem_nhds (hrΩ hy))) fun y hy => (hM y (hrΩ hy)).1).mono inter_subset_left⟩
      · obtain ⟨hL, hb1, -⟩ := hfr x hxF
        exact ⟨ball x 1, ball_mem_nhds x one_pos, _, ((hL.holderOnWith_of_norm_le
          (fun y hy => (hb1 y hy).trans (mul_le_of_le_one_right M.coe_nonneg (mem_ball.1 hy.2).le))
          hα1.le).mono (inter_comm _ _).subset)⟩
  obtain ⟨M₀, hM₀⟩ := exists_forall_norm_le_of_isBounded_image (hC₀.isBounded_image hb)
  refine ⟨v, hv, fun x hx => (hΔ x hx).trans (hff' hx), hvc, hvF, max M₀ (max M C₂),
    fun i hi x hx => ?_,
    hC₂.mono_const ((le_max_right _ _).trans (le_max_right _ _))⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    exact (hM₀ x hx).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  · rw [norm_iteratedFDeriv_one]
    exact (hM x hx).1.trans (NNReal.coe_le_coe.2 ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hM x hx).2.trans (NNReal.coe_le_coe.2 ((le_max_left _ _).trans (le_max_right _ _)))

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
  obtain ⟨v, hv, hΔv, hvc, hv0, C, hC, hL⟩ :=
    PDE.exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary
      hα hα1 hbdry hb (hgH.mono subset_closure)
  set u := ofContDiffOn v hv (fun i hi ↦ ⟨(C : ℝ), fun x ↦ hC i hi x x.property⟩)
    ⟨C, HolderWith.restrict_iff.2 hL⟩
  have hu (y : E) (hy : y ∈ (Ω : Set E)) : u.extend y = v y := by
    rw [u.extend_apply_of_mem hy]
    exact ofContDiffOn_apply _ _ _ _ ⟨y, hy⟩
  -- `u` vanishes on `∂Ω`, since `v` is continuous on `closure Ω` and zero on `∂Ω`.
  have huX : u ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ := by
    refine (mem_vanishingOnFrontierSubmodule_iff).2 fun x hx ↦ ?_
    have h := (hvc x (frontier_subset_closure hx)).tendsto.mono_left
      (nhdsWithin_mono x subset_closure)
    rw [hv0 hx, Pi.zero_apply] at h
    exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using (hu y hy).symm)
  refine ⟨⟨u, huX⟩, HolderSpace.ext fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [laplacianL_apply u x (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds x.property) hu),
    hΔv x x.property, hgf]

end CkHolderSpaceOn

end TauCeti
