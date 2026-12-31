/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.Radial.Contraction
import TauCeti.Geometry.Manifold.ExtChartAt.HausdorffMeasure
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.LocalFoliation
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.MeasureTheory.Function.Coarea.UnitDisc

/-!
# Local foliations by pseudoholomorphic discs

Let `(Y, J)` be an almost complex manifold without boundary, modelled on a finite-dimensional real
normed space `E` of dimension at least `4`, such as an almost complex four-manifold, and let
`Z ⊆ Y` be a closed set with finite two-dimensional Hausdorff measure near a point `y`. This file
puts `y` in a chart foliated by `J`-holomorphic discs such that all intersections of the leaves with
`Z` lie inside one compact subdisc of the parameter disc. In Taubes's reconstruction of a
pseudoholomorphic curve from the large-parameter limits of Seiberg–Witten solutions, this is the
chart in which the curve near `y` is read off the intersections of its support `Z` with the leaves.

**The chart.** A foliation by `J`-holomorphic discs (`TauCeti.IsDiscFoliation`) is a `C¹` chart
`e : N × 𝔻 → Y`, with `C¹` inverse, whose leaves `z ↦ e (w, z)` are `J`-holomorphic. The transverse
parameter `w` runs over a whole real normed space `N`, so that the leaves form a continuous family
of discs `𝔻 → Y` over a path-connected space (`TauCeti.IsDiscFoliation.leaves`).

**Existence** (`TauCeti.exists_isDiscFoliation_and_norm_le`). In coordinates centred at `y`, some
`J`-holomorphic disc through `y`, immersed at `y`, meets `Z` in countably many points; the discs
with nearby centres and the same jet parameter `ξ` foliate a neighbourhood of `y`
(`TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable`). Here `ξ` is the first
jet read in a frame `A(x)` moving with the centre `x`: in the fixed coordinates the derivative of
the disc at its centre in the direction `1` is `A(x) ξ`, which varies with `x`. As the central disc
meets `Z` countably often, some small circle in it misses `Z`. Then so does an annulus inside the
circle, and by compactness the same annulus in the nearby leaves. Restricting to these leaves and to
the disc bounded by the circle, and rescaling, gives a foliation whose leaves meet `Z` only at
parameters `‖z‖ ≤ ρ`, with one `ρ < 1` for all leaves
(`ContMDiffOn.exists_isDiscFoliation_of_forall_notMem`). In particular every leaf has compact
preimage of `Z` (`TauCeti.IsDiscFoliation.isCompact_preimage_leaves`).

**Almost every leaf.** The inverse of `e` is locally Lipschitz, so `e⁻¹(Z)` has locally finite
Hausdorff measure when `Z` has finite Hausdorff measure in a chart containing the leaves
(`OpenPartialHomeomorph.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top`). On a
four-manifold, where `N` is a plane, Eilenberg's inequality shows that almost every leaf meets `Z`
in finitely many points if it meets `Z` in a compact set
(`TauCeti.IsDiscFoliation.ae_finite_preimage_leaves`).

**In a chart.** Read in the chart at a point `y`, a foliation is `C¹` on the parameters that map
into the chart (`TauCeti.IsDiscFoliation.chartSource`), and the derivative of its leaves
(`TauCeti.IsDiscFoliation.leafDeriv`) is continuous there, satisfies the Cauchy–Riemann equation for
`J` in that chart and does not vanish. Near the centre the leaves stay close to `e 0`, with
derivative close to that of the central leaf
(`TauCeti.IsDiscFoliation.exists_pos_forall_dist_leafDeriv_lt`).

## Main definitions

* `TauCeti.IsDiscFoliation J e`: `e` is a chart on `N × 𝔻` with `J`-holomorphic leaves.
* `TauCeti.IsDiscFoliation.leaves`: the continuous family of the leaves.
* `TauCeti.IsDiscFoliation.chartSource`, `TauCeti.IsDiscFoliation.leafDeriv`: the parameters that
  map into the chart at a point, and the derivative of the leaves read in that chart.

## Main results

* `TauCeti.exists_isDiscFoliation_and_norm_le`: a foliation at `y`, inside a given neighbourhood,
  whose leaves meet `Z` only at parameters `‖z‖ ≤ ρ < 1`, the central one countably often.
* `ContMDiffOn.exists_isDiscFoliation_of_forall_notMem`: a chart with `J`-holomorphic slices and
  finite-dimensional transverse space `N` shrinks to such a foliation around a slice that misses `Z`
  on an annulus.
* `TauCeti.IsDiscFoliation.ae_finite_preimage_leaves`: almost every leaf with compact preimage of a
  set of finite Hausdorff measure in the dimension of `N` meets the set finitely often.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Complex.UnitDisc
open Complex Filter Metric Set MeasureTheory Module
open scoped Complex.UnitDisc ContDiff Manifold Topology

namespace TauCeti

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- A **foliation by `J`-holomorphic discs**, on an open subset of an almost complex manifold
`(Y, J)`: a `C¹` chart `e : N × 𝔻 → Y`, with `C¹` inverse on its target, defined for all transverse
parameters `w` in the real normed space `N`, whose leaves `z ↦ e (w, z)`, `‖z‖ < 1`, are
`J`-holomorphic. -/
structure IsDiscFoliation (J : SmoothAlmostComplexStructure I Y)
    (e : OpenPartialHomeomorph (N × ℂ) Y) : Prop where
  /-- The leaves are the images of the unit disc, one for each parameter in `N`. -/
  source_eq : e.source = univ ×ˢ ball 0 1
  /-- The chart is `C¹`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, N × ℂ) I 1 e e.source
  /-- The inverse of the chart is `C¹`. -/
  contMDiffOn_symm : ContMDiffOn I 𝓘(ℝ, N × ℂ) 1 e.symm e.target
  /-- The leaves are `J`-holomorphic. -/
  isPseudoholomorphicOn (w : N) :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun z ↦ e (w, z)) (ball 0 1)

variable {J : SmoothAlmostComplexStructure I Y} {e : OpenPartialHomeomorph (N × ℂ) Y} {Z : Set Y}

namespace IsDiscFoliation

/-- The source of a foliation by discs consists of the points `(w, z)` with `‖z‖ < 1`. -/
theorem mem_source_iff (h : IsDiscFoliation J e) {p : N × ℂ} : p ∈ e.source ↔ ‖p.2‖ < 1 := by
  simp [h.source_eq]

/-- The leaves of a foliation are `J`-holomorphic at each point of the unit disc. -/
theorem isPseudoholomorphicAt (h : IsDiscFoliation J e) (w : N) {z : ℂ} (hz : ‖z‖ < 1) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun z ↦ e (w, z)) z :=
  (isPseudoholomorphicOn_iff.1 (h.isPseudoholomorphicOn w) z
    (mem_ball_zero_iff.2 hz)).isPseudoholomorphicAt_of_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))

/-- The continuous family of discs `σ_w : 𝔻 → Y`, `w ∈ N`, given by the leaves of a foliation. -/
def leaves (h : IsDiscFoliation J e) : C(N × 𝔻, Y) where
  toFun p := e (p.1, p.2)
  continuous_toFun := e.continuousOn.comp_continuous (by fun_prop)
    fun p ↦ h.mem_source_iff.2 p.2.norm_lt_one

@[simp]
theorem leaves_apply (h : IsDiscFoliation J e) (p : N × 𝔻) : h.leaves p = e (p.1, p.2) := by
  simp [leaves]

/-- If a leaf of a foliation meets the closed set `Z` only at parameters `‖z‖ ≤ ρ < 1`, its preimage
of `Z` is compact. -/
theorem isCompact_preimage_leaves (h : IsDiscFoliation J e) (hZ : IsClosed Z) {ρ : ℝ} (hρ : ρ < 1)
    (w : N) (hT : ∀ z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ) :
    IsCompact (h.leaves.curry w ⁻¹' Z) :=
  (Complex.UnitDisc.isCompact_setOf_norm_le hρ).of_isClosed_subset
    (hZ.preimage (h.leaves.curry w).continuous) fun z hz ↦
      hT z z.norm_lt_one (by simpa using hz)

section Chart

variable {y : Y}

/-- The part of the parameter domain of a foliation that maps into the chart at `y`. -/
def chartSource (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph (N × ℂ) Y) (y : Y) :
    Set (N × ℂ) :=
  e.source ∩ e ⁻¹' (extChartAt I y).source

omit [NormedSpace ℝ N] [IsManifold I ∞ Y] in
/-- A parameter lies in `chartSource I e y` when it lies in the source of `e` and `e` maps it into
the source of the chart at `y`. -/
@[simp]
theorem mem_chartSource_iff {p : N × ℂ} :
    p ∈ chartSource I e y ↔ p ∈ e.source ∧ e p ∈ (extChartAt I y).source :=
  Iff.rfl

omit [NormedSpace ℝ N] [IsManifold I ∞ Y] in
/-- The part of the parameter domain that maps into the chart at `y` is open. -/
theorem isOpen_chartSource : IsOpen (chartSource I e y) :=
  e.isOpen_inter_preimage (isOpen_extChartAt_source y)

/-- A foliation, read in the chart at `y`, is `C¹` on the parameters that map into the chart. -/
theorem contDiffOn_chart (h : IsDiscFoliation J e) :
    ContDiffOn ℝ 1 (extChartAt I y ∘ e) (chartSource I e y) := by
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp (t := (chartAt H y).source)
    contMDiffOn_extChartAt (h.contMDiffOn.mono inter_subset_left) fun p hp ↦ ?_)
  simpa using hp.2

/-- The derivative of the leaves, read in the chart at `y`: the derivative of `extChartAt I y ∘ e`
at `p` in the direction of the disc factor `ℂ`. -/
def leafDeriv (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph (N × ℂ) Y) (y : Y)
    (p : N × ℂ) : ℂ →L[ℝ] E :=
  fderiv ℝ (extChartAt I y ∘ e) p ∘L ContinuousLinearMap.inr ℝ N ℂ

omit [IsManifold I ∞ Y] in
/-- The derivative of the leaves in the direction `v` is the derivative of the foliation, read in
the chart at `y`, in the direction `(0, v)`. -/
theorem leafDeriv_apply (p : N × ℂ) (v : ℂ) :
    leafDeriv I e y p v = fderiv ℝ (extChartAt I y ∘ e) p (0, v) := by
  simp [leafDeriv]

/-- The derivative of the leaves, read in the chart at `y`, is continuous on the parameters that map
into the chart. -/
theorem continuousOn_leafDeriv (h : IsDiscFoliation J e) :
    ContinuousOn (leafDeriv I e y) (chartSource I e y) :=
  (h.contDiffOn_chart.continuousOn_fderiv_of_isOpen isOpen_chartSource le_rfl).clm_comp
    continuousOn_const

/-- In the chart at `y`, the leaf `z ↦ e (w, z)` has derivative `leafDeriv I e y (w, z)` at `z`. -/
theorem hasFDerivAt_leaf (h : IsDiscFoliation J e) {w : N} {z : ℂ}
    (hp : (w, z) ∈ chartSource I e y) :
    HasFDerivAt (fun z ↦ extChartAt I y (e (w, z))) (leafDeriv I e y (w, z)) z :=
  (((h.contDiffOn_chart).differentiableOn one_ne_zero).differentiableAt
    (isOpen_chartSource.mem_nhds hp)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right w z)

/-- In the chart at `y`, the derivative of a leaf satisfies the Cauchy–Riemann equation
`∂ₛ + J ∂ₜ = 0` for the structure `J` read in that chart. -/
theorem leafDeriv_cauchyRiemann (h : IsDiscFoliation J e) {p : N × ℂ}
    (hp : p ∈ chartSource I e y) : leafDeriv I e y p 1 +
      J.inChart y (extChartAt I y (e p)) (leafDeriv I e y p Complex.I) = 0 := by
  have hhol := h.isPseudoholomorphicAt p.1 (h.mem_source_iff.1 hp.1)
  rw [← SmoothAlmostComplexStructure.ofComplexManifold_self_eq_constSmooth] at hhol
  have := IsPseudoholomorphicAt.fderiv_extChartAt_comp_add_eq_zero_of_mem (c := (0 : ℂ)) y
    (z := p.2) (by simp) (by simpa using hhol) (by simpa using hp.2)
  have heq : extChartAt I y ∘ (fun z ↦ e (p.1, z)) ∘ (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ)).symm =
      fun z ↦ extChartAt I y (e (p.1, z)) := by
    ext z
    simp
  rw [heq, (h.hasFDerivAt_leaf (w := p.1) (z := p.2) hp).fderiv] at this
  exact this

/-- The leaves of a foliation are immersed: in the chart at `y` their derivative does not vanish,
as the chart `e` has a differentiable inverse. -/
theorem leafDeriv_ne_zero (h : IsDiscFoliation J e) {p : N × ℂ} (hp : p ∈ chartSource I e y) :
    leafDeriv I e y p ≠ 0 := by
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  -- The inverse of the foliation chart, read in the chart at `y`, is a left inverse.
  have hx : extChartAt I y (e p) ∈ (extChartAt I y).target := (extChartAt I y).map_source hp.2
  have hsymm : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I y).symm (range I)
      (extChartAt I y (e p)) := mdifferentiableWithinAt_extChartAt_symm hx
  have hinv : MDifferentiableAt I 𝓘(ℝ, N × ℂ) e.symm
      ((extChartAt I y).symm (extChartAt I y (e p))) := by
    rw [(extChartAt I y).left_inv hp.2]
    exact (h.contMDiffOn_symm.mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_target.mem_nhds (e.map_source hp.1))
  have hd := (mdifferentiableWithinAt_iff_differentiableWithinAt.1
    (hinv.comp_mdifferentiableWithinAt _ hsymm)).hasFDerivWithinAt.comp_hasFDerivAt p
    ((h.contDiffOn_chart.differentiableOn one_ne_zero).differentiableAt
      (isOpen_chartSource.mem_nhds hp)).hasFDerivAt
    (.of_forall fun q ↦ (mem_range_self _ : extChartAt I y (e q) ∈ range I))
  have hid : (e.symm ∘ (extChartAt I y).symm) ∘ (extChartAt I y ∘ e) =ᶠ[𝓝 p] id := by
    filter_upwards [isOpen_chartSource.mem_nhds hp] with q hq
    simp only [Function.comp_apply, (extChartAt I y).left_inv hq.2, e.left_inv hq.1, id]
  have hcomp := hd.unique ((hasFDerivAt_id p).congr_of_eventuallyEq hid)
  intro h0
  have h1 : fderiv ℝ (extChartAt I y ∘ e) p (0, 1) = 0 := by
    rw [← leafDeriv_apply, h0, zero_apply]
  have h2 := DFunLike.congr_fun hcomp (0, 1)
  rw [ContinuousLinearMap.comp_apply, h1, map_zero] at h2
  exact zero_ne_one (α := ℂ) (congrArg Prod.snd h2)

/-- The centre `0` of the parameter domain maps into the chart at `e 0`. -/
theorem zero_mem_chartSource (h : IsDiscFoliation J e) :
    (0 : N × ℂ) ∈ chartSource I e (e 0) :=
  ⟨h.mem_source_iff.2 (by simp), mem_extChartAt_source (e 0)⟩

/-- Near the origin the leaves are close to `e 0` in the chart there, with derivative close to that
of the central leaf at `0`. -/
theorem exists_pos_forall_dist_leafDeriv_lt (h : IsDiscFoliation J e) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ ball (0 : N × ℂ) δ, p ∈ chartSource I e (e 0) ∧
      dist (extChartAt I (e 0) (e p)) (extChartAt I (e 0) (e 0)) < r ∧
      dist (leafDeriv I e (e 0) p) (leafDeriv I e (e 0) 0) < ε := by
  have h0 := isOpen_chartSource.mem_nhds (h.zero_mem_chartSource)
  have hcont : ContinuousAt (leafDeriv I e (e 0)) 0 := h.continuousOn_leafDeriv.continuousAt h0
  have hG : ContinuousAt (extChartAt I (e 0) ∘ e) 0 :=
    h.contDiffOn_chart.continuousOn.continuousAt h0
  exact Metric.eventually_nhds_iff_ball.1 ((eventually_mem_set.2 h0).and
    ((Metric.tendsto_nhds.1 hG r hr).and (Metric.tendsto_nhds.1 hcont ε hε)))

end Chart

end IsDiscFoliation

section Hausdorff

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [MeasurableSpace N]
  [BorelSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y}
  {e : OpenPartialHomeomorph (N × ℂ) Y} {Z : Set Y} [FiniteDimensional ℝ N]

/-- **Almost every leaf meets a set of finite area finitely, if at all compactly.** Let the target
of a foliation by `J`-holomorphic discs lie in the domain of the chart at `y`, and let the part of
`Z` in the target have finite `(dim N)`-dimensional Hausdorff measure in the extended chart at `y`.
Then for almost every `w ∈ N`, for an additive Haar measure, the leaf over `w` meets `Z` in a finite
set if its preimage of `Z` is compact. For closed `Z` this compactness follows from a bound
`‖z‖ ≤ ρ < 1` on the parameters in `Z` (`TauCeti.IsDiscFoliation.isCompact_preimage_leaves`). -/
theorem IsDiscFoliation.ae_finite_preimage_leaves (h : IsDiscFoliation J e) (ν : Measure N)
    [ν.IsAddHaarMeasure] {y : Y} (hy : e.target ⊆ (chartAt H y).source)
    (hμ : μH[finrank ℝ N] (extChartAt I y '' (Z ∩ e.target)) ≠ ⊤) :
    ∀ᵐ w ∂ν, IsCompact (h.leaves.curry w ⁻¹' Z) → (h.leaves.curry w ⁻¹' Z).Finite := by
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  filter_upwards [ν.ae_finite_setOf_unitDisc_of_isCompact (S := e ⁻¹' Z) fun p _ hp ↦
    e.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top h.contMDiffOn_symm hy
      (Nat.cast_nonneg _) hμ (h.mem_source_iff.2 hp)] with w hw
  have heq : {z : 𝔻 | (w, (z : ℂ)) ∈ e ⁻¹' Z} = h.leaves.curry w ⁻¹' Z := by
    ext z
    simp
  rwa [heq] at hw

end Hausdorff

section Shrink

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}

/-- **Shrinking a chart foliated by discs around its central leaf.** Let `N` be a finite-dimensional
real normed space, and let `e₀` be a `C¹` chart of `(Y, J)` with `C¹` inverse, defined near
`{0} × closedBall 0 R` in `N × ℂ`, whose slices `z ↦ e₀ (w, z)` are `J`-holomorphic. Let `Z` be a
closed set that the slice over `0` does not meet for `ρ R ≤ ‖z‖ ≤ R`. Then there is a foliation by
`J`-holomorphic discs in the target of `e₀`, whose leaf over `w` is `z ↦ e₀ (θ w, R z)` for a map
`θ : N → N` with `θ 0 = 0`, all of whose leaves meet `Z` only at parameters `‖z‖ ≤ ρ`. -/
theorem _root_.ContMDiffOn.exists_isDiscFoliation_of_forall_notMem
    {e₀ : OpenPartialHomeomorph (N × ℂ) Y}
    (hC : ContMDiffOn 𝓘(ℝ, N × ℂ) I 1 e₀ e₀.source)
    (hC' : ContMDiffOn I 𝓘(ℝ, N × ℂ) 1 e₀.symm e₀.target)
    (hhol : ∀ p ∈ e₀.source, IsPseudoholomorphicAt
      (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J (fun z ↦ e₀ (p.1, z)) p.2)
    (hZ : IsClosed Z) {R ρ : ℝ} (hR : 0 < R) (hsrc : ∀ z : ℂ, ‖z‖ ≤ R → (0, z) ∈ e₀.source)
    (hann : ∀ z : ℂ, ρ * R ≤ ‖z‖ → ‖z‖ ≤ R → e₀ (0, z) ∉ Z) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) Y, IsDiscFoliation J e ∧ e.target ⊆ e₀.target ∧
      (∃ θ : N → N, θ 0 = 0 ∧ ∀ w z, e (w, z) = e₀ (θ w, R • z) ∧
        (‖z‖ < 1 → (θ w, R • z) ∈ e₀.source)) ∧
      ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ := by
  -- By compactness of the closed disc, the hypotheses on the slice over `0` persist nearby.
  have htube : ∀ᶠ w in 𝓝 (0 : N), ∀ z ∈ closedBall (0 : ℂ) R,
      (w, z) ∈ e₀.source ∧ (ρ * R ≤ ‖z‖ → e₀ (w, z) ∉ Z) := by
    refine (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
    refine (e₀.open_source.eventually_mem (hsrc z hz')).and ?_
    rcases lt_or_ge ‖z‖ (ρ * R) with h | h
    · filter_upwards [(continuous_snd.norm.continuousAt (x := ((0 : N), z))).eventually_lt_const h]
        with p hp hp' using absurd hp hp'.not_gt
    · filter_upwards [(e₀.continuousAt (hsrc z hz')).eventually_mem
        (hZ.isOpen_compl.mem_nhds (hann z h hz'))] with p hp _ using hp
  obtain ⟨δ, hδ, hball⟩ := Euclidean.nhds_basis_ball.eventually_iff.1 htube
  -- Shrink `N` to a small Euclidean ball about `0`, and the closed disc of radius `R` to `𝔻`.
  obtain ⟨Θ, hΘs, hΘ, hΘ', hΘeq⟩ :=
    exists_radialContraction_eq_openPartialHomeomorph (0 : N) (κ := δ⁻¹ ^ 2) (by positivity)
  set φ := Θ.prod (OpenPartialHomeomorph.unitBallBall (0 : ℂ) R hR)
  have hφ_apply (p : N × ℂ) : φ p = (Θ p.1, R • p.2) := by simp [φ]
  have hΘ0 : Θ 0 = 0 := by simp [hΘeq]
  have hφs : φ.source = univ ×ˢ ball 0 1 := by simp [φ, hΘs]
  have hΘδ (w : N) : Θ w ∈ Euclidean.ball 0 δ := hΘeq ▸ radialContraction_mem_ball 0 w hδ
  have hnorm {z : ℂ} : ‖R • z‖ = R * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  have hφ {p : N × ℂ} (hp : ‖p.2‖ < 1) :
      φ p ∈ e₀.source ∧ (ρ * R ≤ ‖(φ p).2‖ → e₀ (φ p) ∉ Z) := by
    rw [hφ_apply]
    exact hball (hΘδ p.1) _ (mem_closedBall_zero_iff.2
      (hnorm.trans_le (mul_le_of_le_one_right hR.le hp.le)))
  have hsource : (φ.trans e₀).source = univ ×ˢ ball 0 1 := by
    rw [OpenPartialHomeomorph.trans_source, hφs, inter_eq_left]
    exact fun p hp ↦ (hφ (mem_ball_zero_iff.1 hp.2)).1
  refine ⟨φ.trans e₀, ⟨hsource, ?_, ?_, fun w ↦ ?_⟩, fun x hx ↦ hx.1,
    ⟨Θ, hΘ0, fun w z ↦ ⟨by simp [hφ_apply], fun hz ↦ by
      simpa [hφ_apply] using (hφ (p := (w, z)) hz).1⟩⟩,
    fun w z hz hzZ ↦ ?_⟩
  · have hC₁ : ContDiffOn ℝ 1 φ φ.source := (hΘ.of_le (by simp)).prodMap
      (OpenPartialHomeomorph.contDiff_unitBallBall hR).contDiffOn
    exact hC.comp (hC₁.contMDiffOn.mono fun p hp ↦ hp.1) fun p hp ↦ hp.2
  · have hC₁ : ContDiffOn ℝ 1 φ.symm φ.target := (hΘ'.of_le (by simp)).prodMap
      (OpenPartialHomeomorph.contDiff_unitBallBall_symm hR).contDiffOn
    exact hC₁.contMDiffOn.comp (hC'.mono fun x hx ↦ hx.1) fun x hx ↦ hx.2
  · -- The leaf over `w` is the slice over `Θ w`, in the coordinate of the disc of radius `R`.
    have hu : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
        (fun z ↦ e₀ (Θ w, z)) (ball 0 R) := isPseudoholomorphicOn_iff.2 fun z hz ↦
      (hhol (Θ w, z) (hball (hΘδ w) z
        (ball_subset_closedBall hz)).1).isPseudoholomorphicWithinAt
    simpa [hφ_apply] using hu.comp_add_mul hR subset_rfl
  · by_contra! hlt
    refine (hφ (p := (w, z)) hz).2 ?_ hzZ
    rw [hφ_apply, hnorm, mul_comm]
    exact mul_le_mul_of_nonneg_left hlt.le hR.le

end Shrink

section Existence

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {Z : Set Y}

/-- A chart of `(Y, J)` at `y` with `J`-holomorphic slices, the slice through `y` meeting `Z` in
countably many points: the coordinate chart of
`TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable` read in `Y`. -/
private theorem exists_openPartialHomeomorph_isPseudoholomorphicAt_and_countable
    (hE : 4 ≤ finrank ℝ E) (hN : finrank ℝ N + 2 = finrank ℝ E)
    (J : SmoothAlmostComplexStructure I Y) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) Y, 0 ∈ e.source ∧ e 0 = y ∧ e.target ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, N × ℂ) I 1 e e.source ∧ ContMDiffOn I 𝓘(ℝ, N × ℂ) 1 e.symm e.target ∧
      (∀ p ∈ e.source, IsPseudoholomorphicAt
        (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J (fun z ↦ e (p.1, z)) p.2) ∧
      {z | (0, z) ∈ e.source ∧ e (0, z) ∈ Z}.Countable := by
  obtain ⟨e₁, h0, he0, heC, heC', hCR, hcount⟩ :=
    exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable hE hN
      ((J.contDiffAt_inChart y (mem_extChartAt_target y)).of_le (by simp))
      (by filter_upwards [extChartAt_target_mem_nhds (I := I) y] with z hz w
          using J.inChart_inChart y hz w) one_pos
      (ne_top_of_le_ne_top hZ (measure_mono inter_subset_left))
  -- The extended chart at `y`, as an open partial homeomorphism, restricted to `U`.
  set ψ := ((chartAt H y).transHomeomorph I.toHomeomorph).restrOpen (interior U) isOpen_interior
  have hψs (x : E) : ψ.symm x = (extChartAt I y).symm x := by simp [ψ]
  have hψ (x : Y) : ψ x = extChartAt I y x := by simp [ψ]
  have hsrc : ψ.source ⊆ (extChartAt I y).source ∩ U := fun x hx ↦
    ⟨by simpa using hx.1, interior_subset hx.2⟩
  have htgt : ψ.target ⊆ (extChartAt I y).target := fun x hx ↦ by
    rw [← ψ.right_inv hx, hψ]
    exact (extChartAt I y).map_source (hsrc (ψ.map_target hx)).1
  have hy : extChartAt I y y ∈ ψ.target := by
    rw [← hψ]
    exact ψ.map_source ⟨by simp, mem_interior_iff_mem_nhds.2 hU⟩
  refine ⟨e₁.trans ψ.symm, ⟨h0, by simpa [he0] using hy⟩, by simp [he0, hψs],
    fun x hx ↦ (hsrc hx.1).2, ?_, ?_, fun p hp ↦ ?_,
    hcount.mono fun z hz ↦ mem_ofPred.2 ⟨hz.1.1, ?_⟩⟩
  · refine ((contMDiffOn_extChartAt_symm y).comp (heC.mono inter_subset_left).contMDiffOn
      fun p hp ↦ htgt hp.2).congr fun p _ ↦ hψs _
  · refine (heC'.contMDiffOn.comp ((contMDiffOn_extChartAt (I := I) (x := y)).mono fun x hx ↦ ?_)
      fun x hx ↦ ?_).congr fun x _ ↦ congrArg e₁.symm (hψ x)
    · simpa using (hsrc hx.1).1
    · rw [mem_preimage, ← hψ]
      exact hx.2
  · have hd : DifferentiableAt ℝ (fun z ↦ e₁ (p.1, z)) p.2 :=
      ((heC.differentiableOn one_ne_zero p hp.1).differentiableAt
        (e₁.open_source.mem_nhds hp.1)).comp p.2 (by fun_prop)
    refine (isPseudoholomorphicAt_extChartAt_symm_comp J y hd (htgt hp.2)
      (hCR p hp.1)).congr_of_eventuallyEq (.of_forall fun z ↦ hψs _)
  · have hzt : e₁ (0, z) ∈ ψ.target := hz.1.2
    exact ⟨ψ.symm (e₁ (0, z)), ⟨hz.2, (hsrc (ψ.map_target hzt)).2⟩, by rw [← hψ, ψ.right_inv hzt]⟩

/-- **A local foliation by pseudoholomorphic discs adapted to a closed set of finite area.** Let
`(Y, J)` be an almost complex manifold without boundary, modelled on a space `E` of dimension at
least `4`, and `N` a real normed space of dimension `dim E - 2`. Let `Z ⊆ Y` be closed, with
image of `Z ∩ U` in the extended chart at `y` of finite two-dimensional Hausdorff measure for some
neighbourhood `U` of `y`. Then there is a foliation `e` of a neighbourhood of `y = e (0, 0)` inside
`U` by `J`-holomorphic discs and a `ρ < 1` such that every leaf meets `Z` only at parameters
`‖z‖ ≤ ρ`, and the leaf through `y` meets `Z` in countably many points. -/
theorem exists_isDiscFoliation_and_norm_le (hE : 4 ≤ finrank ℝ E)
    (hN : finrank ℝ N + 2 = finrank ℝ E) (J : SmoothAlmostComplexStructure I Y)
    (hZc : IsClosed Z) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) Y, IsDiscFoliation J e ∧ e 0 = y ∧ e.target ⊆ U ∧
      {z | ‖z‖ < 1 ∧ e (0, z) ∈ Z}.Countable ∧
      ∃ ρ < 1, ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ := by
  have : FiniteDimensional ℝ N := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e₀, h0, he0, htgt, hC, hC', hhol, hcount⟩ :=
    exists_openPartialHomeomorph_isPseudoholomorphicAt_and_countable hE hN J hU hZ
  have hcont : ContinuousAt (fun z : ℂ ↦ ((0 : N), z)) 0 := by fun_prop
  obtain ⟨R₀, hR₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually_mem (e₀.open_source.mem_nhds h0))
  -- A circle of radius `R < R₀` in the central leaf that misses `Z`.
  obtain ⟨R, hRn, hR, hRR₀⟩ :=
    ((hcount.image (‖·‖)).dense_compl ℝ).exists_between hR₀
  have hsrc (z : ℂ) (hz : ‖z‖ ≤ R) : ((0 : N), z) ∈ e₀.source :=
    hball z (mem_ball_zero_iff.2 (hz.trans_lt hRR₀))
  have hcontOn : ContinuousOn (fun z : ℂ ↦ e₀ (0, z)) (closedBall 0 R) :=
    e₀.continuousOn.comp (by fun_prop) fun z hz ↦ hsrc z (mem_closedBall_zero_iff.1 hz)
  -- By compactness, the central leaf misses `Z` for `r ≤ ‖z‖ ≤ R`, for some `r < R`.
  obtain ⟨r, ⟨-, hrR⟩, hr⟩ := exists_pos_lt_subset_ball hR
    (hcontOn.preimage_isClosed_of_isClosed isClosed_closedBall hZc) fun z hz ↦
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h ↦
        hRn ⟨z, ⟨hsrc z h.le, hz.2⟩, h⟩)
  have hρ : r / R < 1 := (div_lt_one hR).2 hrR
  obtain ⟨e, he, het, ⟨θ, hθ0, hθ⟩, hT⟩ :=
    hC.exists_isDiscFoliation_of_forall_notMem hC' hhol hZc hR hsrc
    (ρ := r / R) fun z hz hzR hzZ ↦ by
      rw [div_mul_cancel₀ _ hR.ne'] at hz
      exact hz.not_gt (mem_ball_zero_iff.1 (hr ⟨mem_closedBall_zero_iff.2 hzR, hzZ⟩))
  have he0' (z : ℂ) : e (0, z) = e₀ (0, R • z) := by
    rw [(hθ 0 z).1, hθ0]
  refine ⟨e, he, ?_, het.trans htgt, ?_, _, hρ, hT⟩
  · rw [← Prod.mk_zero_zero, he0' 0, smul_zero, Prod.mk_zero_zero, he0]
  · refine (hcount.preimage (smul_right_injective ℂ hR.ne')).mono fun z hz ↦ ?_
    refine ⟨hsrc _ ?_, he0' z ▸ hz.2⟩
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hz.1.le

end Existence

end TauCeti
