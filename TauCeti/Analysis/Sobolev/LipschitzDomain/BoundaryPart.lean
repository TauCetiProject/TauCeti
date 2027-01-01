/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.AdmissibleBoundaryPart
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
public import TauCeti.Analysis.Sobolev.W1p.BoundaryPart
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Normed.Module.DiamFrontier
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Trace.Epigraph.AdmissibleBoundaryPart
import TauCeti.Analysis.Sobolev.W1p.BoundaryPart.AddHaar
import TauCeti.Analysis.Sobolev.W1p.BoundaryPart.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.BoundaryPart.Localization
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Boundary parts of a Lipschitz domain: trace characterization and Poincaré–Friedrichs

Let `Ω ⊆ ℝ × E` be a bounded Lipschitz domain, `σ` normalized `dim E`-dimensional Euclidean
Hausdorff measure on `frontier Ω`, `T : W^{1,p}(Ω) → Lᵖ(frontier Ω, σ)` the trace operator
(`TauCeti.W1p.frontierTrace`), `1 ≤ p < ∞`, and `Γ` a set. This file proves the following facts
about the space `W^{1,p}_Γ(Ω)` of Sobolev functions vanishing on `Γ`
(`TauCeti.w1pVanishingOnSubmodule`).

* With no boundary part, nothing is imposed: `W^{1,p}_∅(Ω) = W^{1,p}(Ω)`, because restrictions of
  test functions on the whole space are dense in `W^{1,p}(Ω)`. This holds on every bounded
  Lipschitz domain of a finite-dimensional inner product space, for every additive Haar measure.
* Every `u ∈ W^{1,p}_Γ(Ω)` has trace zero `σ`-almost everywhere on `Γ`. The generators vanish on
  `closure Γ` and are continuous up to the boundary, so their traces vanish there, and the trace is
  continuous. No regularity of `Γ` is used. In a boundary-part chart (`Set.IsBoundaryPartChart`),
  which presents `Γ` inside its cylinder as the part of the graph over a base region `B`, zero trace
  on `Γ` is zero local chart trace on `B`.
* Conversely, for `Γ` missing `Ω`, a function whose trace vanishes on `Γ` lies in `W^{1,p}_Γ(Ω)` as
  soon as it does so near each point of `closure Γ ∩ closure (frontier Ω \ Γ)`, the relative
  boundary of `Γ` in the frontier, where the Dirichlet and Neumann parts meet. Membership in
  `W^{1,p}_Γ(Ω)` is local (`TauCeti.mem_w1pVanishingOnSubmodule_of_forall_mem_closure`); away from
  `closure Γ` a cutoff product lies in `W^{1,p}_Γ(Ω)` by density, and near a point around which
  the frontier lies in `Γ` it has zero trace, so it lies in `W^{1,p}_0(Ω)`. In particular the trace
  characterization `W^{1,p}_Γ(Ω) = {u | T u = 0 on Γ}` holds when `closure Γ` and
  `closure (frontier Ω \ Γ)` are disjoint.
* **The trace characterization** `W^{1,p}_Γ(Ω) = {u | T u = 0 on Γ}` holds for every admissible
  boundary part `Γ` (`Set.IsAdmissibleBoundaryPart`). Near a point of the relative boundary of `Γ`,
  a boundary-part chart presents `Γ` as the part of a Lipschitz graph over an admissible base region
  `B`. For a cutoff `ψ` supported in its cylinder, zero trace on `Γ` is zero graph trace over `B` of
  the chart localization of `ψ u`, which then vanishes on the part of the graph over `B`
  (`W1p.mem_w1pVanishingOnSubmodule_iff_normalEpigraphTrace_ae_eq_zero_of_isAdmissibleBaseRegion`),
  and undoing the localization gives `ψ u ∈ W^{1,p}_Γ(Ω)`. Equivalently, `u - g ∈ W^{1,p}_Γ(Ω)` is
  the Dirichlet condition `T u = T g` on `Γ`.
* **Poincaré–Friedrichs**: if `Ω` is moreover connected and `Γ` charges the frontier,
  `σ(Γ) > 0`, there is a constant `C` with `‖u‖_{Lᵖ(Ω)} ≤ C ‖∇u‖_{Lᵖ(Ω)}` for every
  `u ∈ W^{1,p}_Γ(Ω)`. The argument is Peetre's compact-error estimate, in the form
  `TauCeti.W1p.exists_norm_value_le_mul_norm_gradient_of_isCompactOperator` shared with
  Poincaré–Wirtinger, with Rellich compactness of `W^{1,p}(Ω) → Lᵖ(Ω)`
  (`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain`) as the compact error. It
  needs the gradient to have no kernel on the closed subspace `W^{1,p}_Γ(Ω)`: a function there
  with zero gradient is a constant `c` on the connected `Ω`, its trace is `c`, and the trace
  vanishes on `Γ`, a set of positive surface measure, so `c = 0`.

The hypothesis `σ(Γ) > 0` cannot be dropped: for `Γ = ∅` the constant `1` has zero gradient and
nonzero norm. Neither can connectedness: on two disjoint balls with `Γ` on the frontier of the
first, the function equal to `0` on the first ball and `1` on the second is a counterexample.

The boundary-value problems are stated on a bounded Lipschitz domain `U` of a finite-dimensional
inner product space `F` such as `EuclideanSpace ℝ ι`, for an additive Haar measure `μ` on `F`. In
that generality this file proves zero trace on `Γ`, the trace characterization when the relative
boundary of `Γ` is empty and for every admissible boundary part, and the Poincaré–Friedrichs
inequality, for the trace `TauCeti.W1p.frontierTraceOfIsLipschitzDomain` and
`(dim F - 1)`-dimensional surface measure. The Poincaré–Friedrichs inequality is proved directly on
`U`, by the argument above. Both traces vanish on `Γ` by
`TauCeti.W1p.apply_ae_eq_zero_of_mem_w1pVanishingOnSubmodule`. The trace characterizations are
transported from the model space, in two steps. The change of Haar measure
`TauCeti.W1p.addHaarEquivL` keeps the trace
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_addHaarEquivL`) and vanishing on `Γ`
(`TauCeti.W1p.addHaarEquivL_mem_w1pVanishingOnSubmodule_iff`), so `μ` may be taken to be Lebesgue
measure. A boundary chart of `U` is an affine isometry onto a Lipschitz domain of `ℝ × E`; in its
coordinates the trace of `U` is the model-space trace
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_frontierTrace_compAffineIsometryEquivL`), and
an admissible boundary part of `U` is one of the image (`Set.IsAdmissibleBoundaryPart.image`).

## Main declarations

* `TauCeti.w1pVanishingOnSubmodule_empty_of_isLipschitzDomain`: `W^{1,p}_∅(U) = W^{1,p}(U)`.
* `TauCeti.W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule`: functions in
  `W^{1,p}_Γ(Ω)` have zero trace on `Γ`.
* `TauCeti.W1p.lipschitzChartTrace_ae_eq_zero_of_isBoundaryPartChart`: zero trace on `Γ` gives zero
  local trace over the base region of a boundary-part chart.
* `TauCeti.W1p.mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero_of_forall_mem_closure_inter`:
  the converse reduced to neighbourhoods of the relative boundary of `Γ`, and
  `TauCeti.W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_disjoint_closure`: the
  trace characterization when that relative boundary is empty.
* `TauCeti.W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_lipschitzChartTrace_ae_eq_zero`: a cutoff
  product with zero local chart trace on an admissible base region lies in `W^{1,p}_Γ(Ω)`.
* `TauCeti.W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_isBoundaryPartChart`: the converse for
  cutoffs supported in a boundary-part chart with admissible base region.
* `W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart`: the
  trace characterization of `W^{1,p}_Γ(Ω)` for an admissible boundary part, and
  `W1p.sub_mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_of_isAdmissibleBoundaryPart`: its
  form as the Dirichlet condition on `Γ`.
* `W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain`:
  the Poincaré–Friedrichs inequality on `W^{1,p}_Γ(U)`, and its form
  `W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_affineIsometryEquiv`
  on an open set carried onto a Lipschitz domain of `ℝ × E` by an affine isometry.
* `TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule` and
  `TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_sub_mem_w1pVanishingOnSubmodule`:
  the zero trace on `Γ` and the Dirichlet condition it gives, on a Lipschitz domain of a Euclidean
  space.
* `mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_disjoint_closure`,
  in the namespace `TauCeti.W1p`: the trace characterization on a Lipschitz domain of a Euclidean
  space when the relative boundary of `Γ` is empty.
* `mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero` and
  `sub_mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq`, in the namespace
  `Set.IsAdmissibleBoundaryPart`: the trace characterization on a Lipschitz domain of a Euclidean
  space for an admissible boundary part, and its form as the Dirichlet condition on `Γ`.

## References

* S. Bauer, D. Pauly, M. Schomburg, *The Maxwell compactness property in bounded weak Lipschitz
  domains with mixed boundary conditions*, SIAM J. Math. Anal. 48 (2016), Lemma 3.1 and
  Appendix A (the trace characterization for `p = 2` in dimension three, by localization in
  boundary charts) and Theorem 4.8 (the Poincaré–Friedrichs inequality for `p = 2` in dimension
  three).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 2 (functions of zero
  trace).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.1, Theorem 1 (the compactness
  argument for Poincaré inequalities).
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Distributions Gradient ContDiff Topology

universe u

namespace TauCeti

/-- **No boundary part, no condition.** On a bounded Lipschitz domain `U` of a nontrivial
finite-dimensional real inner product space, for every additive Haar measure and `p < ∞`,
`W^{1,p}_∅(U)` is all of `W^{1,p}(U)`: every restriction of a test function on the whole space is
a generator, and these are dense. -/
theorem w1pVanishingOnSubmodule_empty_of_isLipschitzDomain {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E) (hb : Bornology.IsBounded (U : Set F)) :
    w1pVanishingOnSubmodule mu U p ∅ = ⊤ :=
  w1pVanishingOnSubmodule_empty_eq_top_iff.2
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain hp hU hb)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Γ : Set (WithLp 2 (ℝ × E))}

/-- **Functions vanishing on `Γ` have zero trace on `Γ`.** On a bounded Lipschitz domain and for
`p < ∞`, the trace of every `u ∈ W^{1,p}_Γ(Ω)` vanishes almost everywhere on `Γ` for surface
measure on the frontier. No regularity of `Γ` is assumed. -/
theorem W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω p}
    (hu : u ∈ w1pVanishingOnSubmodule volume Ω p Γ) :
    W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0 :=
  W1p.apply_ae_eq_zero_of_mem_w1pVanishingOnSubmodule (fun φ =>
    W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)) hu

/-- **Zero trace on a boundary part gives zero chart trace over its base region.** On a bounded
Lipschitz domain and for `p < ∞`, let a Lipschitz chart present `Γ`, inside its cylinder, as the
part of the graph lying over the base region `B` (`Set.IsBoundaryPartChart`). If the trace of `u`
vanishes almost everywhere on `Γ` for surface measure, then the local trace of `u` through the
chart vanishes at almost every point of `B`. -/
theorem W1p.lipschitzChartTrace_ae_eq_zero_of_isBoundaryPartChart (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ} {B : Set E}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsBoundaryPartChart Γ e φ L' a b B) (hφ : φ 0 = 0)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0) :
    ∀ᵐ y ∂(volume : Measure E), y ∈ B → W1p.lipschitzChartTrace hp
      (hc.isLipschitzChart.isLipschitzChartWith hφ) ψ hψ hψM hgM hs u y = 0 := by
  have h := hc.isLipschitzChart.isLipschitzChartWith hφ
  filter_upwards [W1p.lipschitzChartTrace_ae_eq_zero_of_frontierTrace_ae_eq_zero hp hΩ hb h hψ
      hψM hgM hs hu, W1p.lipschitzChartTrace_ae_eq_zero_of_notMem hp hΩ hb h hψ hψM hgM hs u]
    with y hyΓ hyC hyB
  -- Inside the cylinder the graph point over `y ∈ B` is the image of a point of `Γ`; outside it the
  -- local trace vanishes anyway.
  by_cases hC : normalGraphEmbedding φ y ∈ normalCylinder a b
  · exact hyΓ (hc.setOf_inter_normalCylinder_subset ⟨by simpa using hyB, hC⟩)
  · exact hyC hC

/-! ### The trace characterization away from the relative boundary of `Γ`

The trace characterization `W^{1,p}_Γ(Ω) = {u | T u = 0 on Γ}` is local. Away from `closure Γ`,
a cutoff product `ψ u` vanishes near `Γ` and lies in `W^{1,p}_Γ(Ω)` outright. Near a point of `Γ`
around which the frontier lies in `Γ`, the trace of `ψ u` is `ψ T u`, which vanishes on the whole
frontier, so `ψ u ∈ W^{1,p}_0(Ω)`. The only points where more is needed are those of
`closure Γ ∩ closure (frontier Ω \ Γ)`, the relative boundary of `Γ` in the frontier, where the
Dirichlet and Neumann parts meet. -/

/-- **Cutoffs supported away from `closure Γ`.** On a bounded Lipschitz domain and for `p < ∞`,
if the support of `ψ` misses `closure Γ`, then `ψ u ∈ W^{1,p}_Γ(Ω)` for every `u ∈ W^{1,p}(Ω)`. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_disjoint (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hψΓ : Disjoint (tsupport ψ) (closure Γ)) (u : W1p volume Ω p) :
    W1p.contDiffSMul ψ hψ hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  have hu : u ∈ w1pVanishingOnSubmodule volume Ω p ∅ := by
    rw [w1pVanishingOnSubmodule_empty_of_isLipschitzDomain hp hΩ.isLipschitzDomain hb]
    exact ClosedSubmodule.mem_top
  simpa only [empty_union] using
    W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_union hψ hψM hgM hψΓ hu

/-- **Cutoffs supported where the frontier lies in `Γ`.** On a bounded Lipschitz domain and for
`p < ∞`, let `Γ` miss `Ω` and let the trace of `u` vanish almost everywhere on `Γ`. If every
frontier point in the support of `ψ` lies in `Γ`, then `ψ u ∈ W^{1,p}_0(Ω) ⊆ W^{1,p}_Γ(Ω)`. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓΩ : Disjoint Γ (Ω : Set (WithLp 2 (ℝ × E))))
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hψΓ : frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ Function.support ψ ⊆ Γ) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0) :
    W1p.contDiffSMul ψ hψ hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  refine w1p0Submodule_le_w1pVanishingOnSubmodule hΓΩ ?_
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero hp hΩ hb, Lp.eq_zero_iff_ae_eq_zero]
  -- The trace of `u` vanishes at almost every frontier point where `ψ` is nonzero.
  have hu' : ∀ᵐ x ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))),
      x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ Function.support ψ →
        W1p.frontierTrace hp hΩ hb u x = 0 := by
    rw [Measure.restrict_restrict' isClosed_frontier.measurableSet] at hu
    exact ae_imp_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (subset_inter hψΓ inter_subset_left) hu)
  -- So the trace `ψ T u` of `ψ u` vanishes almost everywhere on the frontier.
  filter_upwards [W1p.frontierTrace_contDiffSMul_ae hp hΩ hb hψ hψM hgM u,
    ae_restrict_of_ae hu', ae_restrict_mem isClosed_frontier.measurableSet] with x hx hux hxF
  rw [hx, Pi.zero_apply]
  by_cases hxψ : ψ x = 0
  · rw [hxψ, zero_mul]
  · rw [hux ⟨hxF, hxψ⟩, mul_zero]

/-- **Reduction of the trace characterization to the relative boundary of `Γ`.** On a bounded
Lipschitz domain and for `p < ∞`, let `Γ` miss `Ω` and let the trace of `u ∈ W^{1,p}(Ω)` vanish
almost everywhere on `Γ`. Suppose that every point of `closure Γ ∩ closure (frontier Ω \ Γ)` has
a neighbourhood `U` such that `ψ u ∈ W^{1,p}_Γ(Ω)` for every smooth `ψ` bounded together with its
gradient on `Ω` and supported in `U`. Then `u ∈ W^{1,p}_Γ(Ω)`. -/
theorem W1p.mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero_of_forall_mem_closure_inter
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓΩ : Disjoint Γ (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0)
    (hloc : ∀ x ∈ closure Γ ∩ closure (frontier (Ω : Set (WithLp 2 (ℝ × E))) \ Γ), ∃ U ∈ 𝓝 x,
      ∀ (ψ : WithLp 2 (ℝ × E) → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ}
        (hψM : ∀ y ∈ Ω, |ψ y| ≤ M) (hgM : ∀ y ∈ Ω, ‖∇ ψ y‖ ≤ M), tsupport ψ ⊆ U →
          W1p.contDiffSMul ψ hψ hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ) :
    u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  refine mem_w1pVanishingOnSubmodule_of_forall_mem_closure hb fun x _ => ?_
  by_cases hxΓ : x ∈ closure Γ
  · by_cases hxF : x ∈ closure (frontier (Ω : Set (WithLp 2 (ℝ × E))) \ Γ)
    · exact hloc x ⟨hxΓ, hxF⟩
    -- Near `x` every frontier point lies in `Γ`.
    refine ⟨(closure (frontier (Ω : Set (WithLp 2 (ℝ × E))) \ Γ))ᶜ,
      isClosed_closure.isOpen_compl.mem_nhds hxF, fun ψ hψ M hψM hgM hψU => ?_⟩
    refine W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero hp hΩ hb hΓΩ
      hψ hψM hgM (fun y hy => ?_) hu
    by_contra hyΓ
    exact hψU (subset_tsupport ψ hy.2) (subset_closure ⟨hy.1, hyΓ⟩)
  -- Near `x` there is no point of `closure Γ`.
  exact ⟨(closure Γ)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hxΓ,
    fun ψ hψ M hψM hgM hψU => W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_disjoint hp hΩ
      hb hψ hψM hgM (subset_compl_iff_disjoint_right.1 hψU) u⟩

/-- **The trace characterization for a boundary part that is closed and open in the frontier.**
On a bounded Lipschitz domain and for `p < ∞`, let `Γ` miss `Ω`, and let `closure Γ` be disjoint
from `closure (frontier Ω \ Γ)`, as happens when `Γ` is closed and open in the frontier, such as
one of the two boundary spheres of an annulus. Then `u ∈ W^{1,p}(Ω)` lies in `W^{1,p}_Γ(Ω)`
exactly when its trace vanishes almost everywhere on `Γ`. -/
theorem W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_disjoint_closure
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓΩ : Disjoint Γ (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓ : Disjoint (closure Γ) (closure (frontier (Ω : Set (WithLp 2 (ℝ × E))) \ Γ)))
    (u : W1p volume Ω p) :
    u ∈ w1pVanishingOnSubmodule volume Ω p Γ ↔
      W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0 :=
  ⟨W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hΩ hb, fun hu =>
    W1p.mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero_of_forall_mem_closure_inter hp hΩ
      hb hΓΩ hu fun x hx => absurd hx (disjoint_iff_inter_eq_empty.1 hΓ ▸ notMem_empty x)⟩

section Chart

variable {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
  {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}

/-- In chart coordinates, the localization of `u` vanishes on the part of the graph over an
admissible base region `B` on which its local trace vanishes. This is the trace characterization
above a Lipschitz graph, which models interfaces on an inner product space. -/
private theorem W1p.lipschitzChartLocalizeL_mem_w1pVanishingOnSubmodule_of_ae_eq_zero
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b) {B : Set E}
    (hB : B.IsAdmissibleBaseRegion E') (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : ∀ᵐ y ∂(volume : Measure E), y ∈ B →
      W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs u y = 0) :
    W1p.lipschitzChartLocalizeL h ψ hψ hψM hgM hs u ∈
      w1pVanishingOnSubmodule volume (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) p
        {z | z.fst = φ z.snd ∧ z.snd ∈ B} := by
  have hmodel :=
    W1p.mem_w1pVanishingOnSubmodule_iff_normalEpigraphTrace_ae_eq_zero_of_isAdmissibleBaseRegion
      (φ := ⟨φ, h.lipschitzWith.continuous⟩) hp h.lipschitzWith hB
      (W1p.lipschitzChartLocalizeL h ψ hψ hψM hgM hs u)
  exact hmodel.2 (by simpa only [W1p.lipschitzChartTrace_apply] using hu)

/-- **Zero local trace on an admissible base region.** Let `1 ≤ p < ∞`, let `ψ` be a cutoff
supported in the cylinder of a Lipschitz boundary chart `e` of `Ω` with graph `φ`, and let `B` be an
admissible base region such that every point of `Γ` in the cylinder lies, in chart coordinates, on
the part of the graph over `B`. If the local trace of `u ∈ W^{1,p}(Ω)` through the chart
(`TauCeti.W1p.lipschitzChartTrace`) vanishes almost everywhere on `B`, then
`ψ u ∈ W^{1,p}_Γ(Ω)`. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_lipschitzChartTrace_ae_eq_zero
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b) {B : Set E}
    (hB : B.IsAdmissibleBaseRegion E')
    (hΓ : Γ ∩ e ⁻¹' normalCylinder a b ⊆ e ⁻¹' {z | z.fst = φ z.snd ∧ z.snd ∈ B})
    (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : ∀ᵐ y ∂(volume : Measure E), y ∈ B →
      W1p.lipschitzChartTrace hp h ψ hψ hψM hgM hs u y = 0) :
    W1p.contDiffSMul ψ hψ hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  refine W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_lipschitzChartLocalizeL_mem h hψ hψM
    hgM hs hΓ ?_
  -- Model the interfaces on an inner product space: `E` itself when `B` has no interface, and
  -- otherwise `E'` with the inner product of its isometric image in `E`.
  obtain rfl | rfl | ⟨f, β, K, hβ, rfl⟩ := isAdmissibleBaseRegion_iff.1 hB
  · exact W1p.lipschitzChartLocalizeL_mem_w1pVanishingOnSubmodule_of_ae_eq_zero (E' := E) hp h
      isAdmissibleBaseRegion_univ hψ hψM hgM hs hu
  · exact W1p.lipschitzChartLocalizeL_mem_w1pVanishingOnSubmodule_of_ae_eq_zero (E' := E) hp h
      isAdmissibleBaseRegion_empty hψ hψM hgM hs hu
  · let _ : InnerProductSpace ℝ E' := .ofLinearIsometry f.symmInr
    let _ : MeasurableSpace E' := borel E'
    have _ : BorelSpace E' := ⟨rfl⟩
    exact W1p.lipschitzChartLocalizeL_mem_w1pVanishingOnSubmodule_of_ae_eq_zero hp h
      (isAdmissibleBaseRegion_preimage_setOf_lt_fst f hβ) hψ hψM hgM hs hu

end Chart

/-- **Zero trace on `Γ` gives vanishing on `Γ` inside a boundary-part chart.** On a bounded
Lipschitz domain and for `p < ∞`, let a Lipschitz chart centred on the graph present `Γ`, inside
its cylinder, as the part of the graph lying over an admissible base region `B`. If the trace of
`u` vanishes almost everywhere on `Γ`, then `ψ u ∈ W^{1,p}_Γ(Ω)` for every smooth cutoff `ψ`
supported in the cylinder. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_isBoundaryPartChart
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ} {B : Set E}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsBoundaryPartChart Γ e φ L' a b B) (hφ : φ 0 = 0)
    (hB : B.IsAdmissibleBaseRegion E')
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0) :
    W1p.contDiffSMul ψ hψ hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ :=
  W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_lipschitzChartTrace_ae_eq_zero hp
    (hc.isLipschitzChart.isLipschitzChartWith hφ) hB hc.inter_preimage_normalCylinder_subset hψ hψM
    hgM hs
    (W1p.lipschitzChartTrace_ae_eq_zero_of_isBoundaryPartChart hp hΩ hb hc hφ hψ hψM hgM hs hu)

/-- **The trace characterization of `W^{1,p}_Γ(Ω)`.** Let `Ω` be a bounded Lipschitz domain, let
`Γ` be an admissible boundary part of `Ω` (`Set.IsAdmissibleBoundaryPart`), and let
`1 ≤ p < ∞`. Then `u ∈ W^{1,p}(Ω)` lies in `W^{1,p}_Γ(Ω)` exactly when its trace vanishes almost
everywhere on `Γ` for surface measure on the frontier. -/
theorem W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓ : (Ω : Set (WithLp 2 (ℝ × E))).IsAdmissibleBoundaryPart Γ E E') (u : W1p volume Ω p) :
    u ∈ w1pVanishingOnSubmodule volume Ω p Γ ↔
      W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] 0 := by
  refine ⟨W1p.frontierTrace_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hΩ hb, fun hu => ?_⟩
  have hΓΩ : Disjoint Γ (Ω : Set (WithLp 2 (ℝ × E))) :=
    (disjoint_frontier_iff_isOpen.2 Ω.isOpen).mono_left hΓ.subset_frontier
  refine W1p.mem_w1pVanishingOnSubmodule_of_frontierTrace_ae_eq_zero_of_forall_mem_closure_inter hp
    hΩ hb hΓΩ hu fun x hx => ?_
  -- The point `x` lies on the frontier, so it is the centre of a boundary-part chart, inside whose
  -- cylinder every cutoff product lies in `W^{1,p}_Γ(Ω)`.
  have hxF : x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) :=
    isClosed_frontier.closure_subset_iff.2 hΓ.subset_frontier hx.1
  obtain ⟨e, φ, K, a, b, B, hc, hB, hex⟩ := hΓ.exists_isBoundaryPartChart x hxF
  have hxC : e x ∈ normalCylinder a b := hex ▸ zero_mem_normalCylinder
    hc.isLipschitzChart.height_pos hc.isLipschitzChart.radius_pos
  have hφ : φ 0 = 0 := hc.isLipschitzChart.apply_zero_of_mem_frontier hxF hex
  exact ⟨e ⁻¹' normalCylinder a b,
    ((isOpen_normalCylinder a b).preimage e.continuous).mem_nhds hxC,
    fun ψ hψ M hψM hgM hs => W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_isBoundaryPartChart
      hp hΩ hb hc hφ hB hψ hψM hgM hs hu⟩

/-- **The Dirichlet condition on an admissible boundary part.** On a bounded Lipschitz domain, for
an admissible boundary part `Γ` and `1 ≤ p < ∞`, `u - g ∈ W^{1,p}_Γ(Ω)` holds exactly when the
traces of `u` and `g` agree almost everywhere on `Γ` for surface measure on the frontier. -/
theorem W1p.sub_mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_of_isAdmissibleBoundaryPart
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hΓ : (Ω : Set (WithLp 2 (ℝ × E))).IsAdmissibleBoundaryPart Γ E E') (u g : W1p volume Ω p) :
    u - g ∈ w1pVanishingOnSubmodule volume Ω p Γ ↔
      W1p.frontierTrace hp hΩ hb u =ᵐ[((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))).restrict Γ] W1p.frontierTrace hp hΩ hb g := by
  rw [W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart hp
    hΩ hb hΓ, map_sub]
  exact Lp.coeFn_sub_ae_eq_zero_iff _ _

/-! ### Bounded Lipschitz domains of a Euclidean space -/

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {U : Opens F} {Γ' : Set F}
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Functions vanishing on `Γ` have zero trace on `Γ`, on a Lipschitz domain of a Euclidean
space.** Let `U` be a bounded open subset of a nontrivial finite-dimensional real inner product
space satisfying the Lipschitz-domain condition, let `μ` be an additive Haar measure and
`1 ≤ p < ∞`. The trace (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`) of every
`u ∈ W^{1,p}_{Γ'}(U)` vanishes almost everywhere on `Γ'` for surface measure on the frontier. No
regularity of `Γ'` is assumed. -/
theorem W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule
    [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    {u : W1p mu U p} (hu : u ∈ w1pVanishingOnSubmodule mu U p Γ') :
    W1p.frontierTraceOfIsLipschitzDomain (mu := mu) hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
      Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0 :=
  W1p.apply_ae_eq_zero_of_mem_w1pVanishingOnSubmodule (fun φ =>
    W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hU hb φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) le_top φ)) hu

/-- **Functions agreeing modulo `W^{1,p}_Γ` have the same trace on `Γ`.** On a bounded Lipschitz
domain `U` of a Euclidean space and for `p < ∞`, if `u - g ∈ W^{1,p}_{Γ'}(U)` then `T u = T g`
almost everywhere on `Γ'` for surface measure on the frontier. This is the Dirichlet condition
`u = g` on `Γ'` that membership of `u - g` in `W^{1,p}_{Γ'}(U)` imposes. -/
theorem W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_sub_mem_w1pVanishingOnSubmodule
    [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    {u g : W1p mu U p} (hug : u - g ∈ w1pVanishingOnSubmodule mu U p Γ') :
    W1p.frontierTraceOfIsLipschitzDomain (mu := mu) hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
      Measure F).restrict (frontier (U : Set F))).restrict Γ']
        W1p.frontierTraceOfIsLipschitzDomain (mu := mu) hp hU hb g := by
  have h0 := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hU
    hb hug
  rw [map_sub] at h0
  exact (Lp.coeFn_sub_ae_eq_zero_iff _ _).1 h0

/-- Zero trace on `Γ'` in a Euclidean Lipschitz domain `U` gives zero model-space trace of
`u ∘ g⁻¹` on `g Γ'`, in the coordinates of an affine isometry `g` onto a Lipschitz domain of the
model space. -/
private theorem frontierTrace_compAffineIsometryEquivL_ae_eq_zero [Nontrivial F]
    {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀)) {W : Opens (WithLp 2 (ℝ × E₀))} {L : ℝ≥0}
    (hW : (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L)
    (hbW : Bornology.IsBounded (W : Set (WithLp 2 (ℝ × E₀))))
    (hWU : (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' U) {u : W1p volume U p}
    (hu : W1p.frontierTraceOfIsLipschitzDomain hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
      Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0) :
    W1p.frontierTrace hp hW hbW (W1p.compAffineIsometryEquivL g.symm hWU u) =ᵐ[
      ((μHE[finrank ℝ E₀] : Measure (WithLp 2 (ℝ × E₀))).restrict
        (frontier (W : Set _))).restrict (g.symm ⁻¹' Γ')] 0 := by
  have hUW : (U : Set F) = g ⁻¹' W := by
    rw [hWU]; ext; simp
  -- `g` carries surface measure on `Γ'` to surface measure on `g Γ'`.
  have hge : MeasurableEmbedding g := g.toHomeomorph.measurableEmbedding
  have hmpΓ := (g.measurePreserving_euclideanHausdorffMeasure_finrank_sub_one_restrict_frontier
    hUW).restrict_preimage_emb hge (g.symm ⁻¹' Γ')
  rw [show ⇑g ⁻¹' (⇑g.symm ⁻¹' Γ') = Γ' by ext; simp] at hmpΓ
  rw [Filter.EventuallyEq, ← hmpΓ.map_eq, hge.ae_map_iff]
  filter_upwards [ae_restrict_of_ae
      (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_frontierTrace_compAffineIsometryEquivL hp hU hb
        g hW hbW hWU u), hu] with x h1 h2
  rw [Pi.zero_apply] at h2 ⊢
  rw [← h1, h2]

omit [MeasurableSpace F] [BorelSpace F] in
/-- **A boundary chart of a Lipschitz domain of a Euclidean space.** A bounded Lipschitz domain
`U` with nonempty frontier is carried by an affine isometry `g` onto a bounded Lipschitz domain `W`
of the model space `ℝ × E'`, once `E'` has the inner product, finite dimension and Borel structure
of its image in `F`. These structures are built in the proof, so this is stated as an eliminator,
which carries a property `Q E'` of the fibre over to them. -/
private theorem boundaryChart_elim (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F)) (hne : (frontier (U : Set F)).Nonempty)
    {Q : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀], Prop} (hQ : Q E') {P : Prop}
    (k : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      [MeasurableSpace E₀] [BorelSpace E₀], Q E₀ → ∀ (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀))
      (W : Opens (WithLp 2 (ℝ × E₀))) (L : ℝ≥0),
      (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L →
      Bornology.IsBounded (W : Set (WithLp 2 (ℝ × E₀))) →
      (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' U → P) : P := by
  obtain ⟨g, L, hL⟩ := hU.exists_isLipschitzDomainWith_image hb hne
  -- Give `E'` the inner product, finite dimension and Borel structure of its image in `F`.
  let e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E') := g.linearIsometryEquiv
  let _ : InnerProductSpace ℝ E' := .ofLinearIsometry e.symmInr
  have _ : FiniteDimensional ℝ E' := e.finiteDimensional_snd
  let _ : MeasurableSpace E' := borel E'
  have _ : BorelSpace E' := ⟨rfl⟩
  exact k E' hQ g ⟨g '' (U : Set F), ((isLipschitzDomainWith_iff _ _).1 hL).1⟩ L hL
    (g.lipschitzWith.isBounded_image hb) (g.toHomeomorph.image_eq_preimage_symm _)

/-- **Transport of a trace characterization from the model space.** On a bounded Lipschitz domain
`U` of a Euclidean space and for `p < ∞`, `u ∈ W^{1,p}_{Γ'}(U)` whenever its trace vanishes almost
everywhere on `Γ'`, provided that in the coordinates of every boundary chart `g` of `U` (as in
`boundaryChart_elim`), zero model-space trace on `g Γ'` gives vanishing on `g Γ'`. -/
private theorem mem_w1pVanishingOnSubmodule_of_frontierTraceOfIsLipschitzDomain_ae_eq_zero
    [Nontrivial F] (hp : p ≠ (∞ : ℝ≥0∞)) (hU : (U : Set F).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (U : Set F))
    {Q : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀], Prop} (hQ : Q E')
    (H : ∀ (E₀ : Type u) [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      [MeasurableSpace E₀] [BorelSpace E₀], Q E₀ → ∀ (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀))
      (W : Opens (WithLp 2 (ℝ × E₀))) (L : ℝ≥0)
      (hW : (W : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L)
      (hbW : Bornology.IsBounded (W : Set (WithLp 2 (ℝ × E₀)))),
      (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' U → ∀ v : W1p volume W p,
      W1p.frontierTrace hp hW hbW v =ᵐ[((μHE[finrank ℝ E₀] : Measure (WithLp 2 (ℝ × E₀))).restrict
        (frontier (W : Set (WithLp 2 (ℝ × E₀))))).restrict (g.symm ⁻¹' Γ')] 0 →
      v ∈ w1pVanishingOnSubmodule volume W p (g.symm ⁻¹' Γ'))
    {mu : Measure F} [mu.IsAddHaarMeasure] {u : W1p mu U p}
    (hu : W1p.frontierTraceOfIsLipschitzDomain hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
      Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0) :
    u ∈ w1pVanishingOnSubmodule mu U p Γ' := by
  -- Neither the trace nor vanishing on `Γ'` depends on the Haar measure, so take it to be Lebesgue.
  rw [← W1p.frontierTraceOfIsLipschitzDomain_addHaarEquivL hp hU hb volume] at hu
  rw [← W1p.addHaarEquivL_mem_w1pVanishingOnSubmodule_iff mu volume]
  generalize W1p.addHaarEquivL mu volume u = u at hu ⊢
  rcases (frontier (U : Set F)).eq_empty_or_nonempty with hfr | hne
  · -- With empty frontier `U` is empty, and `u = 0`.
    have hUe := hb.eq_empty_of_frontier_eq_empty hfr
    rw [show u = 0 from W1p.ext_value (Lp.ext (by simp [hUe, Filter.EventuallyEq]))]
    exact zero_mem _
  refine boundaryChart_elim hU hb hne hQ fun E₀ _ _ _ _ _ hQ₀ g W L hL hbW hWU => ?_
  -- In the coordinates of `g`, the model-space hypothesis applies to `u ∘ g⁻¹` and `g Γ'`.
  rw [← W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff g.symm hWU]
  exact H E₀ hQ₀ g W L hL hbW hWU _
    (frontierTrace_compAffineIsometryEquivL_ae_eq_zero hp hU hb g hL hbW hWU hu)

namespace W1p

/-- **The trace characterization on a Lipschitz domain of a Euclidean space, for a boundary part
that is closed and open in the frontier.** Let `U` be a bounded open subset of a nontrivial
finite-dimensional real inner product space satisfying the Lipschitz-domain condition, let `μ` be an
additive Haar measure and `1 ≤ p < ∞`, let `Γ'` miss `U`, and let `closure Γ'` be disjoint from
`closure (frontier U \ Γ')`, as happens for one of the two boundary spheres of an annulus. Then
`u ∈ W^{1,p}(U)` lies in `W^{1,p}_{Γ'}(U)` exactly when its trace vanishes almost everywhere on `Γ'`
for surface measure on the frontier. -/
theorem
    mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_disjoint_closure
    [Nontrivial F] {mu : Measure F} [mu.IsAddHaarMeasure] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    (hΓU : Disjoint Γ' (U : Set F))
    (hΓ : Disjoint (closure Γ') (closure (frontier (U : Set F) \ Γ'))) (u : W1p mu U p) :
    u ∈ w1pVanishingOnSubmodule mu U p Γ' ↔
      W1p.frontierTraceOfIsLipschitzDomain hp hU hb u =ᵐ[((μHE[finrank ℝ F - 1] :
        Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0 := by
  refine ⟨W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hU hb,
    mem_w1pVanishingOnSubmodule_of_frontierTraceOfIsLipschitzDomain_ae_eq_zero hp hU hb
      (Q := fun _ _ _ => True) trivial fun E₀ _ _ _ _ _ _ g W L hL hbW hWU => ?_⟩
  have hcl (s : Set F) : closure (g.symm ⁻¹' s) = g.symm ⁻¹' closure s :=
    (g.symm.toHomeomorph.preimage_closure s).symm
  have hfrW : frontier (W : Set (WithLp 2 (ℝ × E₀))) = g.symm ⁻¹' frontier (U : Set F) := by
    rw [hWU]
    exact (g.symm.toHomeomorph.preimage_frontier _).symm
  refine fun v => (W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_disjoint_closure
    hp hL hbW ?_ ?_ v).2
  · rw [hWU]
    exact hΓU.preimage _
  · rw [hfrW, ← preimage_sdiff, hcl, hcl]
    exact hΓ.preimage _

end W1p

/-- On a connected Lipschitz domain, a function of `W^{1,p}_{Γ'}(U)` with zero gradient vanishes
when `Γ'` charges the frontier: it is a constant, which is its trace, and the trace vanishes on
`Γ'`. -/
private theorem W1p.eq_zero_of_gradient_eq_zero_of_mem_w1pVanishingOnSubmodule [Nontrivial F]
    {mu : Measure F} [mu.IsAddHaarMeasure] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    (hconn : IsPreconnected (U : Set F))
    (hΓ : (μHE[finrank ℝ F - 1] : Measure F) (Γ' ∩ frontier (U : Set F)) ≠ 0)
    {u : W1p mu U p} (hu : u ∈ w1pVanishingOnSubmodule mu U p Γ')
    (hgrad : W1p.gradient u = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  -- The surface measure on `Γ'` is nonzero, so a property holding almost everywhere there holds
  -- somewhere.
  have hne :
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (U : Set F))).restrict Γ' ≠ 0 := by
    rwa [← Measure.measure_univ_ne_zero, Measure.restrict_apply_univ,
      Measure.restrict_apply' isClosed_frontier.measurableSet]
  have : (ae (((μHE[finrank ℝ F - 1] : Measure F).restrict
      (frontier (U : Set F))).restrict Γ')).NeBot := ae_neBot.2 hne
  -- The trace of `u` is `c` on the frontier and `0` on `Γ'`.
  obtain ⟨x, hxc, hx0⟩ := ((ae_restrict_of_ae
    (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hU hb (f := fun _ => c)
      continuousOn_const hc)).and
        (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hU hb
          hu)).exists
  obtain rfl : c = 0 := by simpa using hxc.symm.trans hx0
  exact W1p.ext_value (by rw [map_zero]; exact Lp.eq_zero_iff_ae_eq_zero.2 hc)

/-- **The Poincaré–Friedrichs inequality.** Let `U` be a bounded connected open subset of a
finite-dimensional real inner product space `F` satisfying the Lipschitz-domain condition, let `μ`
be an additive Haar measure and `1 ≤ p < ∞`, and let `Γ'` meet the frontier of `U` in a set of
positive `(dim F - 1)`-dimensional surface measure. Then there is a constant `C` with
`‖u‖_{Lᵖ(U)} ≤ C ‖∇u‖_{Lᵖ(U)}` for every `u ∈ W^{1,p}_{Γ'}(U)`. The constant depends on `U`, `Γ'`
and `p`, and is not explicit. -/
theorem
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain
    {mu : Measure F} [mu.IsAddHaarMeasure] (hp : p ≠ (∞ : ℝ≥0∞))
    (hU : (U : Set F).IsLipschitzDomain E') (hb : Bornology.IsBounded (U : Set F))
    (hconn : IsPreconnected (U : Set F))
    (hΓ : (μHE[finrank ℝ F - 1] : Measure F) (Γ' ∩ frontier (U : Set F)) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ w1pVanishingOnSubmodule mu U p Γ',
      ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ := by
  -- `Γ'` charges the frontier, so the frontier is nonempty and `F` is not a point.
  have : Nontrivial F := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hfr : frontier (U : Set F) = ∅ :=
      Subsingleton.set_cases (p := fun s : Set F => frontier s = ∅) frontier_empty frontier_univ _
    exact hΓ (by rw [hfr, inter_empty, measure_empty])
  -- The gradient has trivial kernel on the closed subspace `W^{1,p}_{Γ'}(U)`.
  have hdisj : Disjoint (W1p.gradient (mu := mu) (Omega := U) (p := p)).ker
      (w1pVanishingOnSubmodule mu U p Γ').toSubmodule := by
    rw [Submodule.disjoint_def]
    intro u hgrad hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hgrad
    exact W1p.eq_zero_of_gradient_eq_zero_of_mem_w1pVanishingOnSubmodule hp hU hb hconn hΓ hu
      hgrad
  -- Rellich compactness of the value map makes the gradient bounded below there.
  exact W1p.exists_norm_value_le_mul_norm_gradient_of_isCompactOperator
    (W1p.isCompactOperator_value_of_isLipschitzDomain hU hb)
    (w1pVanishingOnSubmodule mu U p Γ').isClosed hdisj

/-- **The Poincaré–Friedrichs inequality on an isometric copy of a Lipschitz domain.** Let an
affine isometry `e` carry the open set `U` of a finite-dimensional inner product space onto a
bounded Lipschitz domain `Ω ⊆ ℝ × E'`, let `U` be connected, let `μ` be an additive Haar measure,
let `1 ≤ p < ∞`, and let `Γ'` meet the frontier of `U` in a set of positive surface measure. Then
there is a constant `C` with `‖u‖_{Lᵖ(U)} ≤ C ‖∇u‖_{Lᵖ(U)}` for every `u ∈ W^{1,p}_{Γ'}(U)`. -/
theorem
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_affineIsometryEquiv
    {Ω : Opens (WithLp 2 (ℝ × E'))} {L : ℝ≥0} {mu : Measure F} [mu.IsAddHaarMeasure]
    (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E'))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E'))))
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E')) (hΩU : (Ω : Set (WithLp 2 (ℝ × E'))) = e.symm ⁻¹' U)
    (hconn : IsPreconnected (U : Set F))
    (hΓ : (μHE[finrank ℝ E'] : Measure F) (Γ' ∩ frontier (U : Set F)) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ w1pVanishingOnSubmodule mu U p Γ',
      ‖W1p.value u‖ ≤ C * ‖W1p.gradient u‖ := by
  -- `U` is the image of `Ω` under `e⁻¹`, so it is a bounded Lipschitz domain.
  have hU : (U : Set F) = e.symm '' Ω := by
    rw [hΩU, e.symm.surjective.image_preimage]
  rw [e.linearIsometryEquiv.finrank_snd] at hΓ
  exact
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain
      (mu := mu) hp (hU ▸ hΩ.isLipschitzDomain.image e.symm)
      (hU ▸ e.symm.lipschitzWith.isBounded_image hb) hconn hΓ

end Intrinsic

end TauCeti

/-! ### Admissible boundary parts of Lipschitz domains of a Euclidean space -/

namespace Set.IsAdmissibleBoundaryPart

open TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {U : Opens F} {Γ' : Set F}
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {mu : Measure F} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The trace characterization on a Lipschitz domain of a Euclidean space, for an admissible
boundary part.** Let `U` be a bounded open subset of a nontrivial finite-dimensional real inner
product space, let `Γ'` be an admissible boundary part of `U` (`Set.IsAdmissibleBoundaryPart`), so
that `U` is a Lipschitz domain, let `μ` be an additive Haar measure and let `1 ≤ p < ∞`. Then
`u ∈ W^{1,p}(U)` lies in `W^{1,p}_{Γ'}(U)` exactly when its trace vanishes almost everywhere on
`Γ'` for surface measure on the frontier. -/
theorem mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΓ : (U : Set F).IsAdmissibleBoundaryPart Γ' E' E'')
    (hb : Bornology.IsBounded (U : Set F))
    (u : W1p mu U p) :
    u ∈ w1pVanishingOnSubmodule mu U p Γ' ↔
      W1p.frontierTraceOfIsLipschitzDomain hp hΓ.isLipschitzDomain hb u =ᵐ[((μHE[finrank ℝ F - 1] :
        Measure F).restrict (frontier (U : Set F))).restrict Γ'] 0 := by
  have hU := hΓ.isLipschitzDomain
  refine ⟨W1p.frontierTraceOfIsLipschitzDomain_ae_eq_zero_of_mem_w1pVanishingOnSubmodule hp hU hb,
    mem_w1pVanishingOnSubmodule_of_frontierTraceOfIsLipschitzDomain_ae_eq_zero hp hU hb
      (Q := fun E₀ _ _ => (U : Set F).IsAdmissibleBoundaryPart Γ' E₀ E'') hΓ
      fun E₀ _ _ _ _ _ hΓ₀ g W L hL hbW hWU => ?_⟩
  -- `g` carries `Γ'` onto an admissible boundary part of `W`.
  have hΓW : (W : Set (WithLp 2 (ℝ × E₀))).IsAdmissibleBoundaryPart (g.symm ⁻¹' Γ') E₀ E'' := by
    have hgU : g '' (U : Set F) = g.symm ⁻¹' U := g.toHomeomorph.image_eq_preimage_symm _
    have hgΓ : g '' Γ' = g.symm ⁻¹' Γ' := g.toHomeomorph.image_eq_preimage_symm _
    rw [hWU, ← hgU, ← hgΓ]
    exact hΓ₀.image g
  exact fun v =>
    (W1p.mem_w1pVanishingOnSubmodule_iff_frontierTrace_ae_eq_zero_of_isAdmissibleBoundaryPart hp hL
      hbW hΓW v).2

/-- **The Dirichlet condition on an admissible boundary part of a Lipschitz domain of a Euclidean
space.** On a bounded open subset `U` of a nontrivial finite-dimensional real inner product space,
for an admissible boundary part `Γ'` of `U`, an additive Haar measure and `1 ≤ p < ∞`,
`u - g ∈ W^{1,p}_{Γ'}(U)` holds exactly when the traces of `u` and `g` agree almost everywhere on
`Γ'` for surface measure on the frontier. -/
theorem sub_mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΓ : (U : Set F).IsAdmissibleBoundaryPart Γ' E' E'')
    (hb : Bornology.IsBounded (U : Set F))
    (u g : W1p mu U p) :
    u - g ∈ w1pVanishingOnSubmodule mu U p Γ' ↔
      W1p.frontierTraceOfIsLipschitzDomain hp hΓ.isLipschitzDomain hb u =ᵐ[((μHE[finrank ℝ F - 1] :
        Measure F).restrict (frontier (U : Set F))).restrict Γ']
          W1p.frontierTraceOfIsLipschitzDomain hp hΓ.isLipschitzDomain hb g := by
  rw [hΓ.mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq_zero hp hb,
    map_sub]
  exact Lp.coeFn_sub_ae_eq_zero_iff _ _

end Set.IsAdmissibleBoundaryPart
