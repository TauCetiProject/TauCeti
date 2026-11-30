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
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Holder.C2HolderBoundary.Flattening
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Boundary.CurvedSecondDerivatives
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.LipschitzRepresentative
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Classical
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
  (`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`).
* **Interior regularity.** `u` agrees almost everywhere with a function `v` that is `C²` in `Ω`
  with `Δv = f` there
  (`TauCeti.PDE.exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith`), and
  `D²v` is `α`-Hölder near every point of `Ω`
  (`TauCeti.PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian`).
* **Regularity up to the boundary.** At a frontier point, the boundary is straightened by a shear
  of Jacobian determinant one (`Set.HasC2HolderBoundary.exists_isChangeOfVariables_halfSpace`),
  and the Sobolev form of `C^{2,α}` regularity up to a curved boundary
  (in the `TauCeti.PDE` namespace,
  `exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables`) makes
  the weak gradient and the weak Hessian of `u` agree almost everywhere with fields that are
  `α`-Hölder up to the boundary. Since `v` is `C²` and represents `u`, its classical gradient and
  Hessian agree with these fields almost everywhere, hence everywhere by continuity: `Dv` and
  `D²v` are `α`-Hölder near the frontier point (in the `TauCeti.PDE` namespace,
  `exists_mem_nhds_holderOnWith_fderiv_and_iteratedFDeriv_two_inter_of_hasC2HolderBoundary`).
  This holds for every divergence-form operator with `C^{1,α}` coefficients.
* **Boundary values.** Once `Dv` is bounded, the extension of `u` by zero has a Lipschitz
  representative near each frontier point `z`, which vanishes at `z` since `z` is a limit of points
  outside `closure Ω` (`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`). It
  agrees with `v` on `Ω`, so `v` tends to `0` at `z` and is Lipschitz near `z`.
* **Assembly.** The local Hölder bounds near the points of the compact set `closure Ω` patch to
  Hölder bounds on `Ω` (`IsCompact.exists_holderOnWith_of_forall_mem_nhds_inter`), first for
  `D²v`, then for `Dv`, then for `v`, and these bound `v` and its derivatives on `Ω`.

## Main declarations

* `exists_mem_nhds_holderOnWith_fderiv_and_iteratedFDeriv_two_inter_of_hasC2HolderBoundary`, in
  the `TauCeti.PDE` namespace: a `C²` representative of a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`
  vanishing on a `C^{2,α}` boundary has `α`-Hölder first and second derivatives near each
  frontier point.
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

/-- **Classical `C^{2,α}` regularity up to a `C^{2,α}` boundary.** Let `0 < α < 1` and let `Ω` be an
open set with `C^{2,α}` boundary. Suppose that, on an open set `W`, `a` is uniformly elliptic with
entries of class `C¹` whose first derivatives are `α`-Hölder near each point, and that
`f ∈ L²(Ω)` is `α`-Hölder up to the boundary near each point of `W ∩ closure Ω`. Let `u ∈ H¹(Ω)`
be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω` that vanishes on `∂Ω ∩ W`, in the sense that
`ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in `W`, and let `g` be `C²` in `Ω` with
`u = g` almost everywhere. Then every frontier point `z ∈ W` has a neighbourhood `T` such that `Dg`
and `D²g` are `α`-Hölder on `T ∩ Ω`. -/
theorem exists_mem_nhds_holderOnWith_fderiv_and_iteratedFDeriv_two_inter_of_hasC2HolderBoundary
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω W : Opens E}
    (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) W)
    (hell : UniformlyEllipticOn W a lam Lam)
    (hda : ∀ x ∈ W, ∃ ρ > 0, ∃ C : ℝ≥0, ∀ i j,
      HolderOnWith C α (fderiv ℝ fun y => a y i j) (ball x ρ))
    {f : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hfH : ∀ x ∈ (W : Set E) ∩ closure Ω, ∃ ρ > 0, ∃ C : ℝ≥0,
      HolderOnWith C α f (ball x ρ ∩ closure Ω))
    {u : W1p volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u (v : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x)
    (hu0 : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      ∃ v : W1p0 volume Ω 2,
        W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x => ψ x * W1p.value u x)
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g Ω) (hug : W1p.value u =ᵐ[volume.restrict Ω] g)
    {z : E} (hz : z ∈ frontier (Ω : Set E)) (hzW : z ∈ W) :
    ∃ T ∈ 𝓝 z, ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ g) (T ∩ Ω) ∧
      HolderOnWith K α (iteratedFDeriv ℝ 2 g) (T ∩ Ω) := by
  -- Straighten the boundary near `z` and write `z = Φ y₀` with `y₀` on the hyperplane.
  obtain ⟨U', U, Φ, Ψ, L, KT, ν, hΦ, hΨ, hΨΦ, hΦΨ, -, hT, hν, himage, hfr, hzU⟩ :=
    hbdry.exists_isChangeOfVariables_halfSpace hz
  have hzΦ : z ∈ Φ '' ({y | ⟪y, ν⟫_ℝ = 0} ∩ U') := hfr ▸ ⟨hz, hzU⟩
  obtain ⟨y₀, ⟨hy₀ν, hy₀U'⟩, rfl⟩ := hzΦ
  -- The Sobolev form of the regularity up to the boundary.
  obtain ⟨V, hV, w, hw, ⟨Q, ⟨CQ, hQ⟩, hwQ⟩, G, ⟨CG, hG⟩, hwG⟩ :=
    exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables
      hα hα1 hΦ hΨ hΨΦ hΦΨ (ne_zero_of_norm_ne_zero (hν ▸ one_ne_zero)) himage hT hy₀U' hy₀ν hzW
      ha hell hda hf hfH hu hu0
  -- On `Ω ⊓ V`, the part of `Ω` near `z`, the weak gradient and Hessian are Hölder fields.
  have hSΩ : Ω ⊓ V ≤ Ω := inf_le_left
  have hSc : ((Ω ⊓ V : Opens E) : Set E) ⊆ closure (Ω : Set E) ∩ V :=
    inter_subset_inter_left _ subset_closure
  have hgS : ContDiffOn ℝ 2 g (Ω ⊓ V : Opens E) := hg.mono inter_subset_left
  have hugS : W1p.value u =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)] g :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hug
  -- The classical gradient of `g` is the Hölder field `Q` on `Ω ⊓ V`.
  have hQeq : EqOn (∇ g) Q (Ω ⊓ V : Opens E) := by
    have hgrad : W1p.gradient (W1p.restrictL hSΩ u)
        =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)] ∇ g :=
      W1p.gradient_ae_eq_of_contDiffOn _ (hgS.of_le one_le_two)
        ((W1p.value_restrictL_ae hSΩ u).trans hugS)
    rw [← hw] at hgrad
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (hgrad.symm.trans hwQ) (Ω ⊓ V).isOpen ?_
      ((hQ.continuousOn hα).mono hSc)
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hgS.continuousOn_fderiv_of_isOpen (Ω ⊓ V).isOpen one_le_two)
  -- The classical Hessian of `g` is the Hölder field `G` on `Ω ⊓ V`.
  have hGeq : EqOn (iteratedGradientChain g 1) G (Ω ⊓ V : Opens E) := by
    have hval : Wkp.value 2 w =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)] g := by
      rw [show Wkp.value 2 w = Wkp.value 1 (Wkp.lowerOrder 1 w) from Wkp.value_succ 1 w,
        Wkp.value_one, hw]
      exact (W1p.value_restrictL_ae hSΩ u).trans hugS
    refine Measure.eqOn_open_of_ae_eq (μ := volume)
      ((Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w hgS hval).symm.trans hwG) (Ω ⊓ V).isOpen
      (fun x hx => ?_) ((hG.continuousOn hα).mono hSc)
    exact (contDiffAt_iteratedGradientChain (m := 0) (hgS.contDiffAt ((Ω ⊓ V).isOpen.mem_nhds hx)) 1
      (by norm_num)).continuousAt.continuousWithinAt
  have hD1 : HolderOnWith CQ α (fderiv ℝ g) (Ω ⊓ V : Opens E) :=
    ((InnerProductSpace.toDual ℝ E).isometry.comp_holderOnWith (hQ.mono hSc)).congr fun x hx => by
      simp only [Function.comp_apply, ← hQeq hx, gradient, LinearIsometryEquiv.apply_symm_apply]
  have hD2 : HolderOnWith CG α (iteratedFDeriv ℝ 2 g) (Ω ⊓ V : Opens E) :=
    ((IteratedGradient.toContinuousMultilinearMapₗᵢ E 1).isometry.comp_holderOnWith
      (hG.mono hSc)).congr fun x hx => by
      rw [Function.comp_apply, ← hGeq hx]
      exact IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain g 1 x
  exact ⟨V, V.isOpen.mem_nhds hV, max CQ CG,
    (hD1.mono_const (le_max_left _ _)).mono (inter_comm _ _).subset,
    (hD2.mono_const (le_max_right _ _)).mono (inter_comm _ _).subset⟩

/-- The weak solution `u ∈ H¹₀(Ω)` of `Δu = f` on a bounded open set `Ω`, for `f` that is
`α`-Hölder on `closure Ω`, together with its `C²` representative `v` in `Ω`, which solves `Δv = f`
there. The weak equation is recorded as `-Δu = -f` against `H¹₀(Ω)`. -/
private theorem exists_w1p0_contDiffOn_laplacian_eq {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Opens E} (hb : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} {K : ℝ≥0}
    (hf : HolderOnWith K α f (closure Ω)) :
    ∃ (u : W1p0 volume Ω 2) (v : E → ℝ), MemLp (fun x => -f x) 2 (volume.restrict Ω) ∧
      (∀ w : W1p0 volume Ω 2, energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2)
        (w : W1p volume Ω 2) = ∫ x in Ω, -f x * W1p.value (w : W1p volume Ω 2) x) ∧
      ContDiffOn ℝ 2 v Ω ∧ W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v ∧
      ∀ x ∈ (Ω : Set E), Δ v x = f x := by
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
  obtain ⟨u, hu, -⟩ :=
    existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hR (hmem.toLp _)
  have hu' (w : W1p0 volume Ω 2) : energyFormH1 (fun _ => 1) 0 0 (u : W1p volume Ω 2)
      (w : W1p volume Ω 2) = ∫ x in Ω, -f x * W1p.value (w : W1p volume Ω 2) x := by
    rw [(isWeakSolutionDirichlet_iff _ u).1 hu w]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx => by simp only [hx])
  obtain ⟨v, hv, hvu, hΔv⟩ :=
    exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith hα hα1 hmem
      (fun x hx => ⟨Ω, Ω.isOpen.mem_nhds hx, K, hfH.mono subset_closure⟩) hu'
  exact ⟨u, v, hmem, hu', hv, hvu, fun x hx => neg_inj.1 (hΔv x hx)⟩

/-- Let `z` be a limit of points outside `closure Ω`, and let `v` be a `C¹` representative in `Ω` of
`u ∈ H¹₀(Ω)` with `‖Dv‖ ≤ M` there. Then `v` is `α`-Hölder on `Ω` near `z` and tends to `0` at `z`:
near `z` it agrees with a Lipschitz representative of the extension of `u` by zero, which vanishes
at `z`. -/
private theorem exists_holderOnWith_and_tendsto_of_mem_closure_compl {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω : Opens E} (u : W1p0 volume Ω 2) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    (hvu : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v) {M : ℝ≥0}
    (hM : ∀ x ∈ (Ω : Set E), ‖fderiv ℝ v x‖ ≤ M) {z : E}
    (hz : z ∈ closure (closure (Ω : Set E))ᶜ) :
    (∃ T ∈ 𝓝 z, ∃ C : ℝ≥0, HolderOnWith C α v (T ∩ Ω)) ∧
      Tendsto v (𝓝[(Ω : Set E)] z) (𝓝 0) := by
  have hgrad : W1p.gradient (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set E)] ∇ v :=
    W1p.gradient_ae_eq_of_contDiffOn _ hv hvu
  obtain ⟨v', hvv', hLv', hv'z⟩ := W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le
    isClosed_closure subset_closure u hz one_pos (M := M) (by
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hgrad] with y hy hyB
      rw [hy hyB.1, norm_gradient_eq_norm_fderiv]
      exact hM y hyB.1)
  -- The Lipschitz representative `v'` is `v` on `Ω` near `z`.
  have h1 : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict ((Ω : Set E) ∩ ball z 1)] v :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hvu
  have h2 : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict ((Ω : Set E) ∩ ball z 1)] v' :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hvv'
  have heq : EqOn v v' ((Ω : Set E) ∩ ball z 1) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) (h1.symm.trans h2) (Ω.isOpen.inter isOpen_ball)
      (hv.continuousOn.mono inter_subset_left) (hLv'.continuousOn.mono inter_subset_right)
  have hv'b (y : E) (hy : y ∈ ball z 1) : ‖v' y‖ ≤ M := by
    have h := hLv'.dist_le_mul y hy z (mem_ball_self one_pos)
    rw [hv'z, dist_zero_right] at h
    exact h.trans (mul_le_of_le_one_right M.coe_nonneg (mem_ball.1 hy).le)
  refine ⟨⟨ball z 1, ball_mem_nhds z one_pos, _,
    ((hLv'.holderOnWith_of_norm_le hv'b hα1).mono inter_subset_left).congr
      fun y hy => (heq ⟨hy.2, hy.1⟩).symm⟩, ?_⟩
  have hcont := (hLv'.continuousOn.continuousAt (ball_mem_nhds z one_pos)).tendsto
  rw [hv'z] at hcont
  refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z one_pos)]
    with y hyΩ hyb
  exact (heq ⟨hyΩ, hyb⟩).symm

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
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1 (hC₂.isBounded_image hb)
  -- `Dv` is `α`-Hölder on `Ω`, inside `Ω` by the mean value inequality on balls.
  obtain ⟨C₁, hC₁⟩ := hkc.exists_holderOnWith_of_forall_mem_nhds_inter subset_closure fun x hx => by
    rcases hclos x hx with hxΩ | hxF
    · obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
      exact ⟨ball x r, ball_mem_nhds x hr, _,
        ((convex_ball x r).holderOnWith_fderiv_of_norm_iteratedFDeriv_two_le hα1.le subset_rfl
          (fun y hy => hv.contDiffAt (Ω.isOpen.mem_nhds (hrΩ hy))) (N := M₂.toNNReal)
          fun y hy => (hM₂ _ (mem_image_of_mem _ (hrΩ hy))).trans
            (Real.le_coe_toNNReal _)).mono inter_subset_left⟩
    · obtain ⟨T, hT, C, hC, -⟩ := hbd x hxF
      exact ⟨T, hT, C, hC⟩
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1 (hC₁.isBounded_image hb)
  refine ⟨C₂, max M₁.toNNReal M₂.toNNReal, hC₂, fun x hx => ⟨?_, ?_⟩⟩
  · exact (hM₁ _ (mem_image_of_mem _ hx)).trans ((Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 (le_max_left _ _)))
  · exact (hM₂ _ (mem_image_of_mem _ hx)).trans ((Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 (le_max_right _ _)))

/-- **Kellogg's theorem for functions.** Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set
with `C^{2,α}` boundary and let `f` be `α`-Hölder on `Ω`. Then the Dirichlet problem `Δv = f` in
`Ω`, `v = 0` on `∂Ω`, has a solution `v` which is `C²` in `Ω` and tends to `0` at every frontier
point, whose derivatives of order at most two are bounded on `Ω`, and whose second derivative is
`α`-Hölder on `Ω`. -/
theorem exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Opens E}
    (hbdry : (Ω : Set E).HasC2HolderBoundary α) (hb : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} {K : ℝ≥0} (hf : HolderOnWith K α f Ω) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v Ω ∧ (∀ x ∈ (Ω : Set E), Δ v x = f x) ∧
      (∀ z ∈ frontier (Ω : Set E), Tendsto v (𝓝[(Ω : Set E)] z) (𝓝 0)) ∧
      ∃ C : ℝ≥0, (∀ i ≤ 2, ∀ x ∈ (Ω : Set E), ‖iteratedFDeriv ℝ i v x‖ ≤ C) ∧
        HolderOnWith C α (iteratedFDeriv ℝ 2 v) Ω := by
  -- The weak solution, its `C²` representative `v`, and the bounds on `Dv` and `D²v`.
  obtain ⟨f', hff', hf'⟩ := hf.exists_eqOn_holderOnWith_closure hα
  obtain ⟨u, v, hmem, hu, hv, hvu, hΔ⟩ := exists_w1p0_contDiffOn_laplacian_eq hα hα1 hb hf'
  obtain ⟨C₂, M, hC₂, hM⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_and_norm_le hα hα1 hbdry hb hf' hmem hu hv hvu hΔ
  -- Frontier points are limits of points outside `closure Ω`, which is a Lipschitz domain, so near
  -- them `v` is Hölder and tends to `0`.
  have hLip : (Ω : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  have hfr (z : E) (hz : z ∈ frontier (Ω : Set E)) :=
    exists_holderOnWith_and_tendsto_of_mem_closure_compl hα1.le u (hv.of_le one_le_two) hvu
      (fun x hx => (hM x hx).1) (by
        rw [hLip.closure_compl_closure]
        exact fun h => hz.2 (by rwa [Ω.isOpen.interior_eq]))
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
      · exact (hfr x hxF).1
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.1 (hC₀.isBounded_image hb)
  refine ⟨v, hv, fun x hx => (hΔ x hx).trans (hff' hx), fun z hz => (hfr z hz).2,
    max M₀.toNNReal (max M C₂), fun i hi x hx => ?_,
    hC₂.mono_const ((le_max_right _ _).trans (le_max_right _ _))⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    exact (hM₀ _ (mem_image_of_mem _ hx)).trans ((Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 (le_max_left _ _)))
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
  obtain ⟨v, hv, hΔv, hv0, C, hC, hL⟩ :=
    PDE.exists_contDiffOn_laplacian_eq_and_holderOnWith_iteratedFDeriv_two_of_hasC2HolderBoundary
      hα hα1 hbdry hb (hgH.mono subset_closure)
  set u := ofContDiffOn v hv (fun i hi ↦ ⟨(C : ℝ), fun x ↦ hC i hi x x.property⟩)
    ⟨C, HolderWith.restrict_iff.2 hL⟩
  have hu (y : E) (hy : y ∈ (Ω : Set E)) : u.extend y = v y := by
    rw [u.extend_apply_of_mem hy]
    exact ofContDiffOn_apply _ _ _ _ ⟨y, hy⟩
  -- `u` vanishes on `∂Ω`, since `v` tends to `0` there.
  have huX : u ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ :=
    (mem_vanishingOnFrontierSubmodule_iff).2 fun x hx ↦ (hv0 x hx).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (hu y hy).symm)
  refine ⟨⟨u, huX⟩, HolderSpace.ext fun x ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [laplacianL_apply u x (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds x.property) hu),
    hΔv x x.property, hgf]

end CkHolderSpaceOn

end TauCeti
