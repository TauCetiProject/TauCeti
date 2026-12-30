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
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.LocalFoliation
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Symplectic.Manifold.LeafCharge
import TauCeti.MeasureTheory.Measure.Hausdorff.LocalInverse

/-!
# Local foliations by pseudoholomorphic discs

Let `(Y, J)` be an almost complex manifold without boundary, modelled on a finite-dimensional real
normed space `E` of dimension at least `4`, such as an almost complex four-manifold, and let
`Z ⊆ Y` be a closed set with finite two-dimensional Hausdorff measure near a point `y`. This file
puts `y` in a chart foliated by `J`-holomorphic discs whose leaves all meet `Z` inside one compact
subdisc of the parameter disc. In Taubes's reconstruction of a pseudoholomorphic curve from the
large-parameter limits of Seiberg–Witten solutions, this is the chart in which the curve near `y` is
read off the intersections of its support `Z` with the leaves.

**The chart.** A foliation by `J`-holomorphic discs (`TauCeti.IsDiscFoliation`) is a `C¹` chart
`e : N × 𝔻 → Y`, with `C¹` inverse, whose leaves `z ↦ e (w, z)` are `J`-holomorphic. The transverse
parameter `w` runs over a whole real normed space `N`, so that the leaves form a continuous family
of discs `𝔻 → Y` over a path-connected space (`TauCeti.IsDiscFoliation.leaves`).

**Existence** (`TauCeti.exists_isDiscFoliation_and_norm_le`). In coordinates centred at `y`, some
`J`-holomorphic disc through `y`, immersed at `y`, meets `Z` in countably many points; the discs
with nearby centres and the same first jet foliate a neighbourhood of `y`
(`TauCeti.exists_openPartialHomeomorph_cauchyRiemann_slice_and_countable`). As the central disc
meets `Z` countably often, some small circle in it misses `Z`. Then so does an annulus inside the
circle, and by compactness the same annulus in the nearby leaves. Restricting to these leaves and to
the disc bounded by the circle, and rescaling, gives a foliation whose leaves meet `Z` only at
parameters `‖z‖ ≤ ρ`, with one `ρ < 1` for all leaves
(`TauCeti.exists_isDiscFoliation_of_forall_notMem`). In particular every leaf has compact preimage
of `Z` (`TauCeti.IsDiscFoliation.isCompact_preimage_leaves`).

**Almost every leaf.** The inverse of `e` is locally Lipschitz, so `e⁻¹(Z)` has locally finite
Hausdorff measure when `Z` has finite Hausdorff measure in a chart containing the leaves
(`TauCeti.IsDiscFoliation.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top`). On a
four-manifold, where `N` is a plane, Eilenberg's inequality shows that almost every leaf meets `Z`
in finitely many points (`TauCeti.IsDiscFoliation.ae_finite_preimage_leaves`).

## Main definitions

* `TauCeti.IsDiscFoliation J e`: `e` is a chart on `N × 𝔻` with `J`-holomorphic leaves.
* `TauCeti.IsDiscFoliation.leaves`: the continuous family of the leaves.

## Main results

* `TauCeti.exists_isDiscFoliation_and_norm_le`: a foliation at `y`, inside a given neighbourhood,
  whose leaves meet `Z` only at parameters `‖z‖ ≤ ρ < 1`, the central one countably often.
* `TauCeti.exists_isDiscFoliation_of_forall_notMem`: a chart with `J`-holomorphic slices shrinks to
  such a foliation around a slice that misses `Z` on an annulus.
* `TauCeti.IsDiscFoliation.ae_finite_preimage_leaves`: almost every leaf meets a set of finite
  Hausdorff measure in the dimension of `N` finitely often.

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

/-- If the leaves of a foliation meet the closed set `Z` only at parameters `‖z‖ ≤ ρ < 1`, every
leaf has compact preimage of `Z`. -/
theorem isCompact_preimage_leaves (h : IsDiscFoliation J e) (hZ : IsClosed Z) {ρ : ℝ} (hρ : ρ < 1)
    (hT : ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ) (w : N) :
    IsCompact (h.leaves.curry w ⁻¹' Z) :=
  (Complex.UnitDisc.isCompact_setOf_norm_le hρ).of_isClosed_subset
    (hZ.preimage (h.leaves.curry w).continuous) fun z hz ↦ hT w z z.norm_lt_one hz

end IsDiscFoliation

section Hausdorff

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [MeasurableSpace N]
  [BorelSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y}
  {e : OpenPartialHomeomorph (N × ℂ) Y} {Z : Set Y}

/-- **Local finiteness of Hausdorff measure in the coordinates of a foliation.** If the target of a
foliation by `J`-holomorphic discs lies in the domain of the chart at `y`, and the part of `Z` in it
has finite `d`-dimensional Hausdorff measure in the extended chart at `y`, then `e⁻¹(Z)` has finite
`d`-dimensional Hausdorff measure near every point of the source. -/
theorem IsDiscFoliation.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top
    (h : IsDiscFoliation J e) {y : Y} (hy : e.target ⊆ (chartAt H y).source) {d : ℝ} (hd : 0 ≤ d)
    (hZ : μH[d] (extChartAt I y '' (Z ∩ e.target)) ≠ ⊤) {p : N × ℂ} (hp : p ∈ e.source) :
    ∃ U ∈ 𝓝 p, μH[d] (e ⁻¹' Z ∩ U) ≠ ⊤ := by
  have hep : e p ∈ (extChartAt I y).source := by simpa using hy (e.map_source hp)
  have hleft : (extChartAt I y).symm (extChartAt I y (e p)) = e p := (extChartAt I y).left_inv hep
  -- The inverse of the coordinate expression of `e` is `C¹`, hence Lipschitz near the point.
  have hg : ContDiffAt ℝ 1 (e.symm ∘ (extChartAt I y).symm) (extChartAt I y (e p)) := by
    refine ContMDiffAt.contDiffAt (ContMDiffAt.comp (I' := I) _ ?_ ?_)
    · rw [hleft]
      exact h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))
    · exact (contMDiffOn_extChartAt_symm y).contMDiffAt
        ((isOpen_extChartAt_target y).mem_nhds ((extChartAt I y).map_source hep))
  obtain ⟨K, t, ht, hK⟩ := hg.exists_lipschitzOnWith
  obtain ⟨U, hU, hZU⟩ := hK.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top
    (f := extChartAt I y ∘ e) ht
    ((continuousAt_extChartAt' hep).comp (e.continuousAt hp))
    (by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      have hq' : e q ∈ (extChartAt I y).source := by simpa using hy (e.map_source hq)
      simp only [Function.comp_apply, (extChartAt I y).left_inv hq', e.left_inv hq])
    hd (ne_top_of_le_ne_top hZ (measure_mono inter_subset_left))
  refine ⟨U ∩ e.source, inter_mem hU (e.open_source.mem_nhds hp),
    ne_top_of_le_ne_top hZU (measure_mono fun q hq ↦ ⟨?_, hq.2.1⟩)⟩
  exact mem_image_of_mem _ ⟨hq.1, e.map_source hq.2.2⟩

variable [FiniteDimensional ℝ N]

/-- **Almost every leaf meets a set of finite area finitely.** Let the leaves of a foliation by
`J`-holomorphic discs, with target in the domain of the chart at `y`, meet the closed set `Z` only
at parameters `‖z‖ ≤ ρ < 1`, and let the part of `Z` in the target have finite `(dim N)`-dimensional
Hausdorff measure in the extended chart at `y`. Then for almost every `w ∈ N`, for an additive Haar
measure, the leaf over `w` meets `Z` in a finite set. -/
theorem IsDiscFoliation.ae_finite_preimage_leaves (h : IsDiscFoliation J e) (ν : Measure N)
    [ν.IsAddHaarMeasure] (hZ : IsClosed Z) {ρ : ℝ} (hρ : ρ < 1)
    (hT : ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ) {y : Y}
    (hy : e.target ⊆ (chartAt H y).source)
    (hμ : μH[finrank ℝ N] (extChartAt I y '' (Z ∩ e.target)) ≠ ⊤) :
    ∀ᵐ w ∂ν, (h.leaves.curry w ⁻¹' Z).Finite := by
  filter_upwards [ae_finite_preimage_of_isCompact ν (σ := h.leaves.curry) (fun w z ↦ by simp)
    fun p _ hp ↦ h.exists_mem_nhds_hausdorffMeasure_preimage_inter_ne_top hy (Nat.cast_nonneg _) hμ
      (h.mem_source_iff.2 hp)] with w hw using hw (h.isCompact_preimage_leaves hZ hρ hT w)

end Hausdorff

section Shrink

variable {N E H Y : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}

/-- The chart `(w, z) ↦ (φ w, R z)` from `N × B(0, 1)` onto `B(0, δ) × B(0, R)`, where `φ` is a
diffeomorphism of `N` onto the ball `B(0, δ)` fixing `0`. -/
private def polydiscChart (N : Type*) [NormedAddCommGroup N] [InnerProductSpace ℝ N] (δ : ℝ)
    {R : ℝ} (hR : R ≠ 0) : OpenPartialHomeomorph (N × ℂ) (N × ℂ) :=
  (OpenPartialHomeomorph.univBall (0 : N) δ).prod
    ((Homeomorph.smulOfNeZero R hR).toOpenPartialHomeomorph.restrOpen (ball 0 1) isOpen_ball)

private theorem polydiscChart_source (δ : ℝ) {R : ℝ} (hR : R ≠ 0) :
    (polydiscChart N δ hR).source = univ ×ˢ ball 0 1 := by
  simp [polydiscChart]

private theorem polydiscChart_apply (δ : ℝ) {R : ℝ} (hR : R ≠ 0) (p : N × ℂ) :
    polydiscChart N δ hR p = (OpenPartialHomeomorph.univBall (0 : N) δ p.1, R • p.2) :=
  rfl

private theorem polydiscChart_mem {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {p : N × ℂ}
    (hp : ‖p.2‖ < 1) : (polydiscChart N δ hR.ne' p).1 ∈ ball 0 δ ∧
      ‖(polydiscChart N δ hR.ne' p).2‖ < R := by
  rw [polydiscChart_apply]
  refine ⟨OpenPartialHomeomorph.univBall_mem_ball hδ _ _, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hR.le]
  exact mul_lt_of_lt_one_right hR hp

private theorem contDiff_polydiscChart (δ : ℝ) {R : ℝ} (hR : R ≠ 0) :
    ContDiff ℝ 1 (polydiscChart N δ hR) :=
  (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk (contDiff_snd.const_smul R)

private theorem contDiffOn_polydiscChart_symm {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : R ≠ 0) :
    ContDiffOn ℝ 1 (polydiscChart N δ hR).symm (polydiscChart N δ hR).target := by
  refine ContDiffOn.prodMk
    (f := fun p : N × ℂ ↦ (OpenPartialHomeomorph.univBall (0 : N) δ).symm p.1)
    (g := fun p : N × ℂ ↦ R⁻¹ • p.2) ?_ (contDiff_snd.const_smul R⁻¹).contDiffOn
  refine OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiff_fst.contDiffOn fun p hp ↦ ?_
  rw [← OpenPartialHomeomorph.univBall_target (0 : N) hδ]
  exact hp.1

/-- **Shrinking a chart foliated by discs around its central leaf.** Let `e₀` be a `C¹` chart of
`(Y, J)` with `C¹` inverse, defined near `{0} × closedBall 0 R` in `N × ℂ`, whose slices
`z ↦ e₀ (w, z)` are `J`-holomorphic, and let `Z` be a closed set that the slice over `0` does not
meet for `ρ R ≤ ‖z‖ ≤ R`. Then there is a foliation by `J`-holomorphic discs in the target of
`e₀`, whose leaf over `0` is `z ↦ e₀ (0, R z)`, all of whose leaves meet `Z` only at parameters
`‖z‖ ≤ ρ`. -/
theorem exists_isDiscFoliation_of_forall_notMem {e₀ : OpenPartialHomeomorph (N × ℂ) Y}
    (hC : ContMDiffOn 𝓘(ℝ, N × ℂ) I 1 e₀ e₀.source)
    (hC' : ContMDiffOn I 𝓘(ℝ, N × ℂ) 1 e₀.symm e₀.target)
    (hhol : ∀ p ∈ e₀.source, IsPseudoholomorphicAt
      (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J (fun z ↦ e₀ (p.1, z)) p.2)
    (hZ : IsClosed Z) {R ρ : ℝ} (hR : 0 < R) (hsrc : ∀ z : ℂ, ‖z‖ ≤ R → (0, z) ∈ e₀.source)
    (hann : ∀ z : ℂ, ρ * R ≤ ‖z‖ → ‖z‖ ≤ R → e₀ (0, z) ∉ Z) :
    ∃ e : OpenPartialHomeomorph (N × ℂ) Y, IsDiscFoliation J e ∧ e.target ⊆ e₀.target ∧
      (∀ z, e (0, z) = e₀ (0, R • z)) ∧ ∀ w z, ‖z‖ < 1 → e (w, z) ∈ Z → ‖z‖ ≤ ρ := by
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
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 htube
  set φ := polydiscChart N δ hR.ne'
  have hφ {p : N × ℂ} (hp : ‖p.2‖ < 1) :
      φ p ∈ e₀.source ∧ (ρ * R ≤ ‖(φ p).2‖ → e₀ (φ p) ∉ Z) :=
    have h := polydiscChart_mem hδ hR hp
    hball _ h.1 _ (mem_closedBall_zero_iff.2 h.2.le)
  have hsource : (φ.trans e₀).source = univ ×ˢ ball 0 1 := by
    rw [OpenPartialHomeomorph.trans_source, polydiscChart_source, inter_eq_left]
    exact fun p hp ↦ (hφ (mem_ball_zero_iff.1 hp.2)).1
  refine ⟨φ.trans e₀, ⟨hsource, ?_, ?_, fun w ↦ ?_⟩, fun x hx ↦ hx.1, fun z ↦ ?_,
    fun w z hz hzZ ↦ ?_⟩
  · exact hC.comp (contDiff_polydiscChart δ hR.ne').contMDiff.contMDiffOn fun p hp ↦ hp.2
  · exact (contDiffOn_polydiscChart_symm hδ hR.ne').contMDiffOn.comp
      (hC'.mono fun x hx ↦ hx.1) fun x hx ↦ hx.2
  · -- The leaf over `w` is the slice over `φ w`, in the coordinate of the disc of radius `R`.
    have hu : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
        (fun z ↦ e₀ ((φ (w, 0)).1, z)) (ball 0 R) := isPseudoholomorphicOn_iff.2 fun z hz ↦
      (hhol ((φ (w, 0)).1, z) (hball _ (polydiscChart_mem hδ hR (by simp)).1 z
        (ball_subset_closedBall hz)).1).isPseudoholomorphicWithinAt
    simpa [φ, polydiscChart_apply] using hu.comp_add_mul hR subset_rfl
  · simp [φ, polydiscChart_apply]
  · by_contra! hlt
    refine (hφ (p := (w, z)) hz).2 ?_ hzZ
    rw [polydiscChart_apply, norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_le_mul_of_nonneg_left hlt.le hR.le

end Shrink

section Existence

variable {N E H Y : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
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
least `4`, and `N` a real inner product space of dimension `dim E - 2`. Let `Z ⊆ Y` be closed, with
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
  -- By compactness, the central leaf misses `Z` for `R - M < ‖z‖ ≤ R`, for some `M > 0`.
  have hK : IsCompact (closedBall (0 : ℂ) R ∩ (fun z ↦ e₀ (0, z)) ⁻¹' Z) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      (hcontOn.preimage_isClosed_of_isClosed isClosed_closedBall hZc) inter_subset_left
  obtain ⟨M, hMR, hM⟩ := hK.exists_forall_le' (f := fun z ↦ R - ‖z‖) (a := 0) (by fun_prop)
    fun z hz ↦ sub_pos.2 ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h ↦
      hRn ⟨z, ⟨hsrc z h.le, hz.2⟩, h⟩)
  have hρ : 1 - M / (2 * R) < 1 := sub_lt_self 1 (by positivity)
  obtain ⟨e, he, het, he0', hT⟩ := exists_isDiscFoliation_of_forall_notMem hC hC' hhol hZc hR hsrc
    (ρ := 1 - M / (2 * R)) fun z hz hzR hzZ ↦ by
      have h1 := hM z ⟨mem_closedBall_zero_iff.2 hzR, hzZ⟩
      have h2 : (1 - M / (2 * R)) * R = R - M / 2 := by field_simp
      linarith
  refine ⟨e, he, ?_, het.trans htgt, ?_, _, hρ, hT⟩
  · rw [← Prod.mk_zero_zero, he0' 0, smul_zero, Prod.mk_zero_zero, he0]
  · refine (hcount.preimage (smul_right_injective ℂ hR.ne')).mono fun z hz ↦ ?_
    refine ⟨hsrc _ ?_, he0' z ▸ hz.2⟩
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hz.1.le

end Existence

end TauCeti
