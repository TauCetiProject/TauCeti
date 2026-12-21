/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Velocity

/-!
# Parallel transport along smooth families of paths

Let `A` be a connection form on a smooth principal `G`-bundle `P → B`, whose structure group is
modelled on a complete space without boundary. Parallel transport along a `C²` path `γ` of the base
is the horizontal lift `TauCeti.PrincipalBundle.horizontalLift A γ s p₀`. For `1 ≤ n` it is
`C^n` in the time when `γ` is `C^(n + 1)`, so it is smooth in the time when `γ` is smooth
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiff_horizontalLift`). This file proves that along
smooth paths it is also smooth in the path: for a family of paths `Γ c` depending smoothly on a
parameter `c` in a normed space `F` with smooth bump functions, and starting points
`S c` over `Γ c s` depending smoothly on `c`, the transports `horizontalLift A (Γ c) s (S c) t`
depend smoothly on `(c, t)`
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffOn_horizontalLift_param`). The statement is
local in the base: the paths stay in the base set of one trivialization, which is how it is used to
build smooth local sections by transport along short paths: over a finite-dimensional base without
boundary, every point `y₀` of the total space has a local section, smooth at the base point of `y₀`,
whose values are transports of `y₀` along smooth paths from its base point that rest at their
endpoints (`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiffAt_section_eq_horizontalLift`).
The paths can be chosen independently of the bundle and the connection, as the chart segments
`TauCeti.chartSegment`
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalLift_chartSegment`), so that
transports of two connections along the same paths are smooth together.

The proof follows the existence proof of horizontal lifts. Over the base set of the preferred
trivialization at a point `b₀`, write `σ (c, t)` for the point over `Γ c t` with coordinate `1`.
A curve `t ↦ σ (c, t) · g t` is horizontal exactly when `g` solves the group equation
`g' = dR_g (a (c, t))` with coefficient `a (c, t) = -A (∂ₜ σ (c, t))`
(`mfderiv_op_smul_rightEvolution_mem_horizontalDistribution`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`).
This coefficient is jointly smooth in `(c, t)`
(`TauCeti.SmoothForm.contDiffOn_apply_mfderiv_param`), and so, after a cutoff in `c`
(`ContDiffOn.exists_contDiff_eqOn_ball_prod_univ`), are the
solutions of the group equation, the right evolutions
(`TauCeti.contMDiff_rightEvolution_param`), by the smooth dependence of flows on parameters.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.contMDiffOn_horizontalLift_param`: parallel transport
  depends smoothly on the parameter of a smooth family of paths and starting points.
* `TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalLift_chartSegment`,
  `TauCeti.PrincipalBundle.exists_forall_contMDiffAt_horizontalLift`: parallel transport along
  the chart segments from a point of the base (`TauCeti.chartSegment`), short paths independent of
  the bundle and of the connection, is smooth for every connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiffAt_section_eq_horizontalLift`: every
  point has a local section, smooth at its base point, whose values are transports of that point
  along smooth paths resting at their endpoints.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (horizontal lifts through the equation in a local section).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Appendix D (smooth dependence of solutions of ordinary differential equations on
  parameters).
-/

public section

noncomputable section

open Bundle Function Manifold Metric MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Parallel transport depends smoothly on the path.** Let `Γ c` be a family of paths of the
base, indexed by the points `c` of an open set `W` of a complete normed space `F` with smooth bump
functions, which is jointly smooth in `(c, t)` and stays in the base set of the preferred
trivialization at a point `b₀`, and let `S c` be smooth starting points over `Γ c s`. Then the
parallel transport `horizontalLift A (Γ c) s (S c) t` of `S c` along `Γ c` from time `s` to time
`t` is jointly smooth in `(c, t)`. -/
theorem contMDiffOn_horizontalLift_param (hA : IsConnectionForm A)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [HasContDiffBump F]
    {Γ : F → ℝ → B} {W : Set F} (hW : IsOpen W) {b₀ : B}
    (hΓ : ContMDiffOn 𝓘(ℝ, F × ℝ) IB ∞ (fun z : F × ℝ ↦ Γ z.1 z.2) (W ×ˢ univ))
    (hΓe : ∀ c ∈ W, ∀ t, Γ c t ∈ (trivializationAt G P b₀).baseSet) {s : ℝ}
    {S : F → ManifoldTotalSpace G P} (hS : ContMDiffOn 𝓘(ℝ, F) (IB.prod IG) ∞ S W)
    (hSΓ : ∀ c ∈ W, proj G P (S c) = Γ c s) :
    ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) ∞
      (fun z : F × ℝ ↦ horizontalLift A (Γ z.1) s (S z.1) z.2) (W ×ˢ univ) := by
  have hle : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast le_top
  have : ContMDiffMul IG (((⊤ : ℕ∞) : ℕ∞ω) + 1) G := ContMDiffMul.of_le hle
  have hWU : IsOpen (W ×ˢ (univ : Set ℝ)) := hW.prod isOpen_univ
  -- The lift `σ (c, t)` of `Γ c t` through the preferred section at `b₀`, and its coefficient.
  set σ : F × ℝ → ManifoldTotalSpace G P := fun z ↦ preferredSection G P b₀ (Γ z.1 z.2)
  have hσ : ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) ∞ σ (W ×ˢ univ) :=
    (contMDiffOn_preferredSection b₀).comp hΓ fun z hz ↦ hΓe z.1 hz.1 z.2
  have hα : ContDiffOn ℝ ∞ (fun z : F × ℝ ↦ -A.val (σ z) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG)
      (fun u ↦ σ (z.1, u)) z.2 1]) (W ×ˢ univ) :=
    (A.contDiffOn_apply_mfderiv_param (n := ⊤) hWU (hσ.of_le hle)).neg
  -- The starting points in fibre coordinates: `S c = σ (c, s) · k c`.
  set k : F → G := fun c ↦ ManifoldTotalSpace.fiberCoord G P b₀ (S c)
  have hk : ContMDiffOn 𝓘(ℝ, F) IG ∞ k W := fun c hc ↦ by
    have hb : proj G P (S c) ∈ (trivializationAt G P b₀).baseSet := (hSΓ c hc).symm ▸ hΓe c hc s
    exact ((ManifoldTotalSpace.contMDiffAt_fiberCoord hb).comp c
      ((hS c hc).contMDiffAt (hW.mem_nhds hc))).contMDiffWithinAt
  have hSk (c : F) (hc : c ∈ W) : S c = op (k c) • σ (c, s) := by
    simp only [σ, k, ← hSΓ c hc, op_fiberCoord_smul_preferredSection
      ((hSΓ c hc).symm ▸ hΓe c hc s : proj G P (S c) ∈ (trivializationAt G P b₀).baseSet)]
  have hcurve (c : F) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F × ℝ) ∞ fun u : ℝ ↦ (c, u) :=
    contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
  rintro ⟨c₀, t₀⟩ ⟨hc₀, -⟩
  -- Near `c₀`, the coefficient agrees with a family `a` which is smooth on all of `F × ℝ`, so the
  -- candidate lifts `t ↦ σ (c, t) · (E t * k c)` are smooth in `(c, t)` and are the lifts.
  obtain ⟨r, hr, hrW, a', ha', haα⟩ := hα.exists_contDiff_eqOn_ball_prod_univ hW hc₀
  set a : F → ℝ → EG := fun c t ↦ a' (c, t)
  have ha : ContDiff ℝ ∞ fun z : F × ℝ ↦ a z.1 z.2 := ha'
  have hE : ContMDiff 𝓘(ℝ, F × ℝ) IG ∞ fun z : F × ℝ ↦ rightEvolution IG G (a z.1) s z.2 :=
    (contMDiff_rightEvolution_param (I := IG) (G := G) (n := ⊤) le_top ha).comp
      (contDiff_fst.contMDiff.prodMk (contMDiff_const.prodMk contDiff_snd.contMDiff))
  have hL : ContMDiffOn 𝓘(ℝ, F × ℝ) (IB.prod IG) ∞
      (fun z ↦ op (rightEvolution IG G (a z.1) s z.2 * k z.1) • σ z) (W ×ˢ univ) :=
    contMDiff_op_smul.comp_contMDiffOn
      (hσ.prodMk (hE.contMDiffOn.mul (hk.comp contDiff_fst.contMDiff.contMDiffOn
        fun z hz ↦ hz.1)))
  have hlift : ∀ z ∈ ball c₀ r ×ˢ (univ : Set ℝ), horizontalLift A (Γ z.1) s (S z.1) z.2 =
      op (rightEvolution IG G (a z.1) s z.2 * k z.1) • σ z := by
    rintro ⟨c, t⟩ ⟨hc, -⟩
    have hcW : c ∈ W := hrW hc
    have hσc : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) ∞ fun u ↦ σ (c, u) :=
      hσ.comp_contMDiff (hcurve c) fun u ↦ ⟨hcW, mem_univ u⟩
    have hΓc : ContMDiff 𝓘(ℝ, ℝ) IB 2 (Γ c) :=
      (hΓ.comp_contMDiff (hcurve c) fun u ↦ ⟨hcW, mem_univ u⟩).of_le (by norm_cast)
    rw [hSk c hcW, hA.horizontalLift_op_smul_eq_op_rightEvolution_smul (a := a c) hΓc
      (hσc.of_le (by norm_cast)) (fun u ↦ proj_preferredSection (hΓe c hcW u))
      ((ha.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_cast))
      (fun u ↦ haα ⟨hc, mem_univ u⟩)]
  exact (((hL (c₀, t₀) ⟨hc₀, mem_univ _⟩).contMDiffAt (hWU.mem_nhds ⟨hc₀, mem_univ _⟩)
    ).congr_of_eventuallyEq (eventually_of_mem ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self hr, mem_univ _⟩) hlift)).contMDiffWithinAt


end IsConnectionForm

/-- **Parallel transport along chart segments is smooth.** Over a finite-dimensional base without
boundary, let `A` be a connection form and `y₀` a point over `b₀`. The transport of `y₀` from time
`0` to time `1` along the chart segment from `b₀` to `b` (`TauCeti.chartSegment`) is smooth in `b`
at `b₀`. The chart segments depend only on the base, not on the bundle or the connection, so
transports for connections on different bundles along the same paths are smooth together. -/
theorem IsConnectionForm.contMDiffAt_horizontalLift_chartSegment [IB.Boundaryless]
    [FiniteDimensional ℝ EB] {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) {b₀ : B} {y₀ : ManifoldTotalSpace G P} (hy₀ : proj G P y₀ = b₀) :
    ContMDiffAt IB (IB.prod IG) ∞ (fun b ↦ horizontalLift A (chartSegment IB b₀ b) 0 y₀ 1) b₀ := by
  set φ := extChartAt IB b₀
  set c₀ := φ b₀
  -- A ball around `c₀` whose points are charts of points of the base set of `P` at `b₀`.
  have hV : IsOpen (φ.target ∩ φ.symm ⁻¹' (trivializationAt G P b₀).baseSet) :=
    (continuousOn_extChartAt_symm b₀).isOpen_inter_preimage (isOpen_extChartAt_target b₀)
      (trivializationAt G P b₀).open_baseSet
  have hc₀ : c₀ ∈ φ.target ∩ φ.symm ⁻¹' (trivializationAt G P b₀).baseSet :=
    ⟨mem_extChartAt_target b₀, by
      rw [mem_preimage, extChartAt_to_inv]
      exact mem_baseSet_trivializationAt G P b₀⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV c₀ hc₀
  -- The chart segments from `c₀` to `c`, run with a smooth transition, stay in the ball.
  have hseg (c : EB) (hc : c ∈ ball c₀ r) (t : ℝ) :
      c₀ + Real.smoothTransition t • (c - c₀) ∈ ball c₀ r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt
      (by rwa [mem_ball, dist_eq_norm] at hc)
  set Γ : EB → ℝ → B := fun c t ↦ φ.symm (c₀ + Real.smoothTransition t • (c - c₀))
  have hΓ : ContMDiffOn 𝓘(ℝ, EB × ℝ) IB ∞ (fun z : EB × ℝ ↦ Γ z.1 z.2) (ball c₀ r ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm b₀).comp
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_snd).smul
        (contDiff_fst.sub contDiff_const))).contMDiff.contMDiffOn
      fun z hz ↦ (hrV (hseg z.1 hz.1 z.2)).1
  have hΓ₀ (c : EB) {t : ℝ} (ht : t ≤ 0) : Γ c t = b₀ := by
    simp [Γ, Real.smoothTransition.zero_of_nonpos ht, φ, c₀]
  have hF := hA.contMDiffOn_horizontalLift_param isOpen_ball hΓ
    (fun c hc t ↦ (hrV (hseg c hc t)).2) (s := 0) contMDiffOn_const
    (fun c _ ↦ hy₀.trans (hΓ₀ c le_rfl).symm)
  have hmem : (c₀, (1 : ℝ)) ∈ ball c₀ r ×ˢ (univ : Set ℝ) := ⟨mem_ball_self hr, mem_univ _⟩
  -- The chart segment from `b₀` to `b` is the path `Γ` at the chart point of `b`.
  have hΓb (b : B) : chartSegment IB b₀ b = Γ (φ b) := funext (chartSegment_apply (I := IB) b₀ b)
  simp only [hΓb]
  exact ((hF _ hmem).contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp
    (I' := 𝓘(ℝ, EB × ℝ)) b₀ (contMDiffAt_extChartAt.prodMk_space contMDiffAt_const)

variable (G P IG) in
/-- **Smooth families of short paths for parallel transport.** Over a finite-dimensional base
without boundary, every point `b₀` has a family of smooth paths `Γ b` from `b₀` to the points `b`
near `b₀`, resting at `b₀` up to time `0` and at `b` from time `1` on, along which parallel
transport is smooth for every connection: for every connection form `A` and every point `y₀` over
`b₀`, the transport of `y₀` along `Γ b` from time `0` to time `1` is smooth in `b` at `b₀`. The
family does not depend on the connection, so transports for two connections along the same paths
can be compared: it is the family of chart segments
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalLift_chartSegment`). -/
theorem exists_forall_contMDiffAt_horizontalLift [IB.Boundaryless] [FiniteDimensional ℝ EB]
    (b₀ : B) :
    ∃ Γ : B → ℝ → B, (∀ᶠ b in 𝓝 b₀, ContMDiff 𝓘(ℝ, ℝ) IB ∞ (Γ b) ∧ (∀ t ≤ 0, Γ b t = b₀) ∧
      (∀ t, 1 ≤ t → Γ b t = b)) ∧
      ∀ {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}, IsConnectionForm A →
        ∀ y₀ : ManifoldTotalSpace G P, proj G P y₀ = b₀ →
          ContMDiffAt IB (IB.prod IG) ∞ (fun b ↦ horizontalLift A (Γ b) 0 y₀ 1) b₀ :=
  ⟨chartSegment IB b₀, (eventually_contMDiff_chartSegment (n := ⊤) univ_mem).mono
      fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
    fun hA _ hy₀ ↦ hA.contMDiffAt_horizontalLift_chartSegment hy₀⟩

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Smooth local sections by parallel transport.** Over a finite-dimensional base without
boundary, every point `y₀` of the total space has a local section `σ` near its base point `b₀`,
smooth at `b₀`, whose value at each `b` near `b₀` is the parallel transport of `y₀` along a smooth
path from `b₀` to `b` which rests at `b₀` up to time `0` and at `b` from time `1` on. -/
theorem exists_contMDiffAt_section_eq_horizontalLift [IB.Boundaryless] [FiniteDimensional ℝ EB]
    (hA : IsConnectionForm A) (y₀ : ManifoldTotalSpace G P) :
    ∃ σ : B → ManifoldTotalSpace G P, ContMDiffAt IB (IB.prod IG) ∞ σ (proj G P y₀) ∧
      ∀ᶠ b in 𝓝 (proj G P y₀), ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧
        (∀ t ≤ 0, γ t = proj G P y₀) ∧ (∀ t, 1 ≤ t → γ t = b) ∧
        σ b = horizontalLift A γ 0 y₀ 1 := by
  obtain ⟨Γ, hΓ, hsmooth⟩ :=
    exists_forall_contMDiffAt_horizontalLift G IG P (IB := IB) (proj G P y₀)
  exact ⟨_, hsmooth hA y₀ rfl,
    hΓ.mono fun b ⟨hγ, h₀, h₁⟩ ↦ ⟨Γ b, hγ, h₀, h₁, rfl⟩⟩

end IsConnectionForm

end PrincipalBundle

end TauCeti
