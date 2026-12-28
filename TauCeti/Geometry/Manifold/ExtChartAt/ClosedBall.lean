/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Geometry.Manifold.ExtChartAt
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Radial
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Closed coordinate balls

A closed ball contained in an extended chart target pulls back to a compact subset of the chart
source. Its membership is the closed coordinate-distance inequality, and the corresponding
strict inequality places a point in its interior. No smoothness or Riemannian metric is needed.

Maps into a compact set `K` of a manifold that converge locally uniformly after composing with a
continuous map `e` injective on `K` (for instance an embedding into a vector space) can be read in
a chart: near a point whose limit value lies in the chart source, the limit and the tail of the
sequence take values in a closed coordinate ball inside the chart target. If moreover the maps are
differentiable, the limit is `C¹` and the derivatives of the coordinate expressions converge, the
coordinate expressions converge uniformly near that point together with their derivatives.

## Main results

* `TauCeti.Manifold.chart_closedBall_properties`: compactness, membership and interior criteria.
* `TauCeti.Manifold.exists_euclidean_coordinates`: a `C²` map `G` into a Euclidean space and an
  open neighbourhood `W` of a point on which the squared distances `‖G - a‖²` have no critical
  points off `G ⁻¹' {a}`, together with a continuous inverse of `G` with values in `W` on a closed
  ball about the value of `G` at the point.
* `TauCeti.Manifold.exists_euclideanChart`: chart coordinates centred at a point of a manifold
  modelled on a finite-dimensional space, read in a Euclidean space, smooth on the chart domain,
  with an inverse continuous on small balls about `0` and mapping them into a given neighbourhood.
* `IsClosed.exists_pos_closedBall_subset_extChartAt_target_and_isCompact_inter`: a closed
  coordinate ball about the chart point, inside the chart target, whose points that are coordinates
  of points of a closed set form a compact set.
* `IsCompact.exists_closedBall_forall_mem_extChartAt_source`: maps into a compact set converging
  locally uniformly through a continuous injection are eventually in a closed coordinate ball
  near each point.
* `IsCompact.exists_closedBall_tendstoUniformlyOn_extChartAt_comp`: for such maps converging in
  `C¹` in a chart, the coordinate expressions converge uniformly with their derivatives on a closed
  ball near each point.
* `TauCeti.contMDiffOn_and_tendstoLocallyUniformlyOn_fderiv_extChartAt_comp_of_forall_exists_ball`:
  `C¹` regularity of a limit and convergence of the derivatives in the charts are local, so they
  follow from the corresponding statements on balls about each point.
* `TauCeti.tendstoLocallyUniformlyOn_fderiv_extChartAt_iUnion`: convergence of the derivatives in
  a chart to limits agreeing with `v` on open sets glues to convergence on their union.
* `TauCeti.tendstoLocallyUniformlyOn_fderiv_extChartAt_comp_congr`: convergence of the derivatives
  in a chart on a set passes to every limit with the same germs at the points of the set.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Corollary 4.14.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section
open Set Topology Metric
open scoped Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A closed ball contained in a manifold chart pulls back to a compact subset
of the chart source, with the expected membership and interior-ball criteria. -/
theorem chart_closedBall_properties
    (p : M) (c : E) {R : ℝ}
    (hball : closedBall c R ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    let e := extChartAt 𝓘(ℝ, E) p
    let C := e.symm '' closedBall c R
    IsCompact C ∧ C ⊆ e.source ∧
      (∀ x ∈ e.source, x ∈ C ↔ ‖e x - c‖ ≤ R) ∧
      (∀ x ∈ e.source, ‖e x - c‖ < R → x ∈ interior C) := by
  let e := extChartAt 𝓘(ℝ, E) p
  let C := e.symm '' closedBall c R
  have hC : IsCompact C := isCompact_extChartAt_symm_image_closedBall hball
  have hCs : C ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  have hmem (x : M) (hx : x ∈ e.source) : x ∈ C ↔ ‖e x - c‖ ≤ R := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [e.right_inv (hball hz)]
      exact mem_closedBall_iff_norm.mp hz
    · intro hnorm
      exact ⟨e x, mem_closedBall_iff_norm.mpr hnorm, e.left_inv hx⟩
  refine ⟨hC, hCs, hmem, ?_⟩
  intro x hx hnorm
  have hO : IsOpen (e.source ∩ e ⁻¹' ball c R) :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hOC : e.source ∩ e ⁻¹' ball c R ⊆ C := by
    intro y hy
    exact (hmem y hy.1).2 (mem_ball_iff_norm.mp hy.2).le
  exact mem_interior.mpr ⟨e.source ∩ e ⁻¹' ball c R, hOC, hO,
    hx, mem_ball_iff_norm.mpr hnorm⟩


end TauCeti.Manifold

namespace TauCeti

open Filter Function

variable {𝕜 E H M X F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [I.Boundaryless] [PseudoMetricSpace X] [ProperSpace X] [MetricSpace F]

/-- About the chart point of `x`, some closed coordinate ball of positive radius lies in the chart
target, and its points that are coordinates of points of a closed set `Q` form a compact set. -/
theorem _root_.IsClosed.exists_pos_closedBall_subset_extChartAt_target_and_isCompact_inter
    [ProperSpace E] {Q : Set M} (hQ : IsClosed Q) (x : M) :
    ∃ ρ > 0, closedBall (extChartAt I x x) ρ ⊆ (extChartAt I x).target ∧
      IsCompact (closedBall (extChartAt I x x) ρ ∩ (extChartAt I x).symm ⁻¹' Q) := by
  obtain ⟨ρ, hρ, hρt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x)
  exact ⟨ρ, hρ, hρt, (isCompact_closedBall _ _).of_isClosed_subset
    (((continuousOn_extChartAt_symm x).mono hρt).preimage_isClosed_of_isClosed
      isClosed_closedBall hQ) inter_subset_left⟩

/-- **Localization in a chart.** Let `uₙ` and `v` map an open set `S` of a proper metric space into
a compact set `K` of a manifold, with `v` continuous and `e ∘ uₙ → e ∘ v` locally uniformly on `S`
for a map `e` continuous and injective on `K`. If `v y` lies in the source of the chart at `α`,
there are a closed coordinate ball `B` about `extChartAt I α (v y)` inside the chart target, a
closed ball about `y` inside `S` and an index `N` such that on that ball `v`, and `uₙ` for `n ≥ N`,
take values in the chart source with coordinates in `B`. -/
theorem _root_.IsCompact.exists_closedBall_forall_mem_extChartAt_source {K : Set M} {e : M → F}
    (hK : IsCompact K) (he : ContinuousOn e K) (he_inj : InjOn e K) {S : Set X} (hS : IsOpen S)
    {u : ℕ → X → M} {v : X → M} (huK : ∀ n, MapsTo (u n) S K) (hv : ContinuousOn v S)
    (hvK : MapsTo v S K) (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    {α : M} {y : X} (hy : y ∈ S) (hyα : v y ∈ (extChartAt I α).source) :
    ∃ κ > 0, closedBall (extChartAt I α (v y)) κ ⊆ (extChartAt I α).target ∧
      ∃ r > 0, closedBall y r ⊆ S ∧ ∃ N, ∀ z ∈ closedBall y r,
        (v z ∈ (extChartAt I α).source ∧
          extChartAt I α (v z) ∈ closedBall (extChartAt I α (v y)) κ) ∧
        ∀ n ≥ N, u n z ∈ (extChartAt I α).source ∧
          extChartAt I α (u n z) ∈ closedBall (extChartAt I α (v y)) κ := by
  set φ := extChartAt I α
  -- A closed coordinate ball about `φ (v y)` inside the chart target, and a radius `ε` such that
  -- points of `K` with images through `e` within `ε` of `e (v y)` have coordinates in it.
  obtain ⟨κ, hκ, hκT⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) α) (φ (v y))
    (φ.map_source hyα)
  have hN : φ.source ∩ φ ⁻¹' ball (φ (v y)) (κ / 2) ∈ 𝓝 (v y) :=
    inter_mem (extChartAt_source_mem_nhds' hyα)
      ((continuousAt_extChartAt' hyα).preimage_mem_nhds (ball_mem_nhds _ (half_pos hκ)))
  obtain ⟨V, hV, hVN⟩ := hK.exists_mem_nhds_inter_preimage_subset he he_inj (hvK hy)
    (mem_nhdsWithin_of_mem_nhds hN)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hin {x : M} (hxK : x ∈ K) (hx : dist (e x) (e (v y)) < ε) :
      x ∈ φ.source ∧ φ x ∈ closedBall (φ (v y)) (κ / 2) :=
    have h := hVN ⟨hxK, hεV (mem_ball.2 hx)⟩
    ⟨h.1, ball_subset_closedBall h.2⟩
  -- A closed ball about `y` on which `e ∘ v` stays within `ε / 2` of `e (v y)`, and an index from
  -- which `e ∘ uₙ` stays within `ε / 2` of `e ∘ v` on it.
  have hev : ContinuousAt (e ∘ v) y :=
    ((he (v y) (hvK hy)).comp (hv y hy) hvK).continuousAt (hS.mem_nhds hy)
  obtain ⟨r₀, hr₀, hr₀S⟩ := Metric.mem_nhds_iff.1 (inter_mem (hS.mem_nhds hy)
    (hev.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))))
  have hcl : closedBall y (r₀ / 2) ⊆ S ∩ (e ∘ v) ⁻¹' ball (e (v y)) (ε / 2) :=
    (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀S
  obtain ⟨N, hNe⟩ := eventually_atTop.1 (hconv.eventually_forall_dist_lt
    (isCompact_closedBall y _) (fun z hz ↦ (hcl hz).1) (half_pos hε))
  refine ⟨κ / 2, half_pos hκ, (closedBall_subset_ball (half_lt_self hκ)).trans hκT, r₀ / 2,
    half_pos hr₀, fun z hz ↦ (hcl hz).1, N, fun z hz ↦
      ⟨hin (hvK (hcl hz).1) ((mem_ball.1 (hcl hz).2).trans (half_lt_self hε)), fun n hn ↦ ?_⟩⟩
  refine hin (huK _ (hcl hz).1) ((dist_triangle _ (e (v z)) _).trans_lt ?_)
  have h₁ := hNe n hn z hz
  have h₂ := mem_ball.1 (hcl hz).2
  simp only [Function.comp_apply] at h₁ h₂
  linarith

end TauCeti

namespace TauCeti

open Filter Function

variable {E H M G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [I.Boundaryless] [NormedAddCommGroup G] [NormedSpace ℝ G] [ProperSpace G] [MetricSpace F]

/-- **The coordinate expressions converge in `C¹` near a point.** Let `uₙ` and `v` map an open set
`S` of a proper normed space into a compact set `K` of a manifold, with `uₙ → v` locally uniformly
through a map `e` continuous and injective on `K`. Let the `uₙ` be differentiable and `v` be `C¹`,
and let the derivatives of the coordinate expressions in the chart at `v y`, for some `y ∈ S`,
converge locally uniformly where `v` lies in the chart source. Then on a closed disc
`closedBall y r ⊆ S` the limit and the tail `u (n + N)` take values in the source of the chart at
`v y`, and the coordinate expressions of the tail converge uniformly to that of `v`, together with
their derivatives. -/
theorem _root_.IsCompact.exists_closedBall_tendstoUniformlyOn_extChartAt_comp {K : Set M}
    {e : M → F} (hK : IsCompact K) (he : ContinuousOn e K) (he_inj : InjOn e K) {S : Set G}
    (hS : IsOpen S) {u : ℕ → G → M} {v : G → M} (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, G) I (u n) S)
    (huK : ∀ n, MapsTo (u n) S K) (hv : ContMDiffOn 𝓘(ℝ, G) I 1 v S) (hvK : MapsTo v S K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S) {y : G} (hy : y ∈ S)
    (hdconv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I (v y) ∘ u n))
      (fderiv ℝ (extChartAt I (v y) ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I (v y)).source)) :
    ∃ r > 0, ∃ N, closedBall y r ⊆ S ∧
      (∀ z ∈ closedBall y r, v z ∈ (extChartAt I (v y)).source ∧
        ∀ n, u (n + N) z ∈ (extChartAt I (v y)).source) ∧
      ContinuousOn (fun z ↦ (z, (extChartAt I (v y) ∘ v) z,
        fderiv ℝ (extChartAt I (v y) ∘ v) z)) (closedBall y r) ∧
      TendstoUniformlyOn (fun n ↦ extChartAt I (v y) ∘ u (n + N)) (extChartAt I (v y) ∘ v)
        atTop (closedBall y r) ∧
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I (v y) ∘ u (n + N)))
        (fderiv ℝ (extChartAt I (v y) ∘ v)) atTop (closedBall y r) := by
  set χ := extChartAt I (v y)
  -- On a disc `B` about `y`, the limit and the tail `u (n + N)` take values in the chart at `v y`.
  obtain ⟨κ, -, -, r, hr, hcl, N, hN⟩ := hK.exists_closedBall_forall_mem_extChartAt_source he
    he_inj hS huK hv.continuousOn hvK hconv hy (mem_extChartAt_source (I := I) (v y))
  have hBS : ball y r ⊆ S := ball_subset_closedBall.trans hcl
  have hvB {z : G} (hz : z ∈ ball y r) : v z ∈ χ.source :=
    (hN z (ball_subset_closedBall hz)).1.1
  have huB (n : ℕ) {z : G} (hz : z ∈ ball y r) : u (n + N) z ∈ χ.source :=
    ((hN z (ball_subset_closedBall hz)).2 (n + N) (Nat.le_add_left N n)).1
  have hχv : ContDiffOn ℝ 1 (χ ∘ v) (ball y r) :=
    contMDiffOn_iff_contDiffOn.1 <| contMDiffOn_extChartAt.comp (hv.mono hBS) fun z hz ↦ by
      rw [mem_preimage, ← extChartAt_source I]
      exact hvB hz
  have hχu (n : ℕ) {z : G} (hz : z ∈ ball y r) : DifferentiableAt ℝ (χ ∘ u (n + N)) z :=
    mdifferentiableAt_iff_differentiableAt.1 <|
      (mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact huB n hz)).comp z
        ((hu (n + N) z (hBS hz)).mdifferentiableAt (hS.mem_nhds (hBS hz)))
  -- The derivatives converge uniformly on the closed disc of radius `r / 2`.
  have hsub : closedBall y (r / 2) ⊆ ball y r := closedBall_subset_ball (half_lt_self hr)
  have hd : TendstoUniformlyOn (fun n ↦ fderiv ℝ (χ ∘ u (n + N))) (fderiv ℝ (χ ∘ v)) atTop
      (closedBall y (r / 2)) := by
    have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (hv.continuousOn.isOpen_inter_preimage hS (isOpen_extChartAt_source (v y)))).1
      hdconv _ (fun z hz ↦ ⟨hBS (hsub hz), hvB (hsub hz)⟩) (isCompact_closedBall _ _)
    rw [← map_add_atTop_eq_nat N] at h
    exact TauCeti.tendstoUniformlyOn_map_iff.1 h
  -- The maps converge pointwise in `M`, as `e` is a homeomorphism from `K` onto its image.
  have hpt {z : G} (hz : z ∈ S) : Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)) :=
    hK.tendsto_nhds_of_tendsto_comp he he_inj (.of_forall fun n ↦ huK n hz) (hvK hz)
      (hconv.tendsto_at hz)
  -- The coordinate expressions converge pointwise, hence uniformly on the disc of radius `r / 2`.
  have hptB {z : G} (hz : z ∈ ball y r) :
      Tendsto (fun n ↦ (χ ∘ u (n + N)) z) atTop (𝓝 ((χ ∘ v) z)) :=
    (continuousAt_extChartAt' (hvB hz)).tendsto.comp
      ((hpt (hBS hz)).comp (tendsto_add_atTop_nat N))
  have hc : TendstoUniformlyOn (fun n ↦ χ ∘ u (n + N)) (χ ∘ v) atTop (ball y (r / 2)) :=
    (uniformCauchySeqOn_ball_of_fderiv (hd.mono ball_subset_closedBall).uniformCauchySeqOn
      (fun n z hz ↦ (hχu n (ball_subset_ball (half_le_self hr.le) hz)).hasFDerivAt)
      (hptB (mem_ball_self hr)).cauchy_map).tendstoUniformlyOn_of_tendsto
      fun z hz ↦ hptB (ball_subset_ball (half_le_self hr.le) hz)
  have hC : closedBall y (r / 4) ⊆ ball y (r / 2) := closedBall_subset_ball (by linarith)
  refine ⟨r / 4, by positivity, N, (hC.trans (ball_subset_ball (half_le_self hr.le))).trans hBS,
    fun z hz ↦ ⟨hvB (hsub (closedBall_subset_closedBall (by linarith) hz)),
      fun n ↦ huB n (hsub (closedBall_subset_closedBall (by linarith) hz))⟩,
    (continuousOn_id.prodMk (hχv.continuousOn.prodMk
      (hχv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl))).mono
      (hC.trans (ball_subset_ball (half_le_self hr.le))),
    hc.mono hC, hd.mono (hC.trans ball_subset_closedBall)⟩

end TauCeti

namespace TauCeti

open Filter Function

variable {𝕜 E H M G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **`C¹` convergence read in charts is local.** Let `v` be continuous on an open set `S` of a
normed space, with values in a set `K` of a manifold. Suppose that near every `y ∈ S`, in the chart
at every `α ∈ K` whose source contains `v y`, there is a ball about `y` on which `v` takes values in
the chart source, its coordinate expression is `C¹`, and the derivatives of the coordinate
expressions of maps `Q i` converge to its derivative locally uniformly. Then `v` is `C¹` on `S`,
and for every `α ∈ K` the derivatives converge locally uniformly on the points of `S` at which `v`
lies in the source of the chart at `α`. -/
theorem contMDiffOn_and_tendstoLocallyUniformlyOn_fderiv_extChartAt_comp_of_forall_exists_ball
    {ι : Type*} {l : Filter ι} {S : Set G} (hS : IsOpen S) {v : G → M} (hv : ContinuousOn v S)
    {K : Set M} (hvK : MapsTo v S K) {Q : ι → G → M}
    (hloc : ∀ α ∈ K, ∀ y ∈ S, v y ∈ (extChartAt I α).source → ∃ r > 0,
      MapsTo v (ball y r) (extChartAt I α).source ∧
      ContDiffOn 𝕜 1 (extChartAt I α ∘ v) (ball y r) ∧
      TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (extChartAt I α ∘ Q i))
        (fderiv 𝕜 (extChartAt I α ∘ v)) l (ball y r)) :
    ContMDiffOn 𝓘(𝕜, G) I 1 v S ∧
      ∀ α ∈ K, TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (extChartAt I α ∘ Q i))
        (fderiv 𝕜 (extChartAt I α ∘ v)) l (S ∩ v ⁻¹' (extChartAt I α).source) := by
  refine ⟨fun y hy ↦ ?_, fun α hα ↦ ?_⟩
  · -- `v` is `C¹` near `y`, read in the chart at its value.
    set χ := extChartAt I (v y)
    obtain ⟨r, hr, hvα, hv1, -⟩ := hloc _ (hvK hy) y hy (mem_extChartAt_source (v y))
    have hvB : ContMDiffOn 𝓘(𝕜, G) I 1 v (ball y r) :=
      ((contMDiffOn_extChartAt_symm (n := 1) (v y)).comp (contMDiffOn_iff_contDiffOn.2 hv1)
        fun z hz ↦ χ.map_source (hvα hz)).congr fun z hz ↦ (χ.left_inv (hvα hz)).symm
    exact (hvB.contMDiffAt (ball_mem_nhds y hr)).contMDiffWithinAt
  · -- The convergence of the derivatives is local.
    rw [(hv.isOpen_inter_preimage hS
      (isOpen_extChartAt_source α)).tendstoLocallyUniformlyOn_iff_forall_tendsto]
    rintro y ⟨hy, hyα⟩
    obtain ⟨r, hr, -, -, hd⟩ := hloc α hα y hy hyα
    exact isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hd y (mem_ball_self hr)

omit [IsManifold I 1 M] in
/-- **Convergence of the derivatives in a chart glues over open sets.** Let `v` agree with `vⱼ` on
the open set `Sⱼ` of a normed space and be continuous there. If the derivatives of the coordinate
expressions of maps `Q i` in the chart at `α` converge locally uniformly to those of `vⱼ` on the
part of `Sⱼ` that `vⱼ` maps into the chart source, then they converge locally uniformly to those of
`v` on the part of `⋃ⱼ Sⱼ` that `v` maps into the chart source. -/
theorem tendstoLocallyUniformlyOn_fderiv_extChartAt_iUnion {ι κ : Type*} {l : Filter ι}
    {S : κ → Set G} (hS : ∀ j, IsOpen (S j)) {v : G → M} {vw : κ → G → M}
    (hv : ∀ j, EqOn v (vw j) (S j)) (hvC : ∀ j, ContinuousOn v (S j)) {Q : ι → G → M} {α : M}
    (hd : ∀ j, TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (extChartAt I α ∘ Q i))
      (fderiv 𝕜 (extChartAt I α ∘ vw j)) l (S j ∩ vw j ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (extChartAt I α ∘ Q i))
      (fderiv 𝕜 (extChartAt I α ∘ v)) l ((⋃ j, S j) ∩ v ⁻¹' (extChartAt I α).source) := by
  rw [iUnion_inter]
  refine tendstoLocallyUniformlyOn_iUnion
    (fun j ↦ (hvC j).isOpen_inter_preimage (hS j) (isOpen_extChartAt_source α)) fun j ↦ ?_
  -- On `Sⱼ`, the parts where `v` and `vⱼ` lie in the chart source agree.
  have hS' : S j ∩ v ⁻¹' (extChartAt I α).source = S j ∩ vw j ⁻¹' (extChartAt I α).source := by
    ext y
    exact and_congr_right fun hy ↦ by rw [mem_preimage, mem_preimage, hv j hy]
  rw [hS']
  exact (hd j).congr_right fun y hy ↦ ((eventuallyEq_of_mem ((hS j).mem_nhds hy.1)
    (hv j)).symm.fun_comp (extChartAt I α)).fderiv_eq (𝕜 := 𝕜)

omit [IsManifold I 1 M] in
/-- Local uniform convergence of the derivatives of maps read in the chart of `M` at `α`, on the
part of a set `S` where the limit `v` lies in the domain of the chart, passes to every limit `w`
with the germ of `v` at the points of `S`. -/
theorem tendstoLocallyUniformlyOn_fderiv_extChartAt_comp_congr {ι : Type*} {l : Filter ι}
    {S : Set G} {Q : ι → G → M} {v w : G → M} (hwv : ∀ y ∈ S, w =ᶠ[𝓝 y] v) {α : M}
    (h : TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (extChartAt I α ∘ Q i))
      (fderiv 𝕜 (extChartAt I α ∘ v)) l (S ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (extChartAt I α ∘ Q i))
      (fderiv 𝕜 (extChartAt I α ∘ w)) l (S ∩ w ⁻¹' (extChartAt I α).source) :=
  (h.mono fun y (hy : y ∈ S ∩ w ⁻¹' _) ↦
    ⟨hy.1, by simpa only [mem_preimage, (hwv y hy.1).eq_of_nhds] using hy.2⟩).congr_right
    fun y hy ↦ ((hwv y hy.1).fun_comp (extChartAt I α)).fderiv_eq.symm

end TauCeti

namespace TauCeti.Manifold

section EuclideanCoordinates

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Euclidean coordinates around a point.** There are a `C²` map `G` from `M` to a Euclidean
space, an open neighbourhood `W` of `p`, and a closed ball about `G p` on which a continuous `Φ`
inverts `G` with values in `W`. On `W` the squared distances `‖G - a‖²` have no critical points
off `G ⁻¹' {a}`. -/
theorem exists_euclidean_coordinates [I.Boundaryless] [T2Space M] (p : M) :
    ∃ (G : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (W : Set M)
      (Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M) (ρ : ℝ),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 2 G ∧ IsOpen W ∧ p ∈ W ∧
      0 < ρ ∧ (∀ x ∈ W, ∀ a, G x ≠ a → mvfderiv I (fun y ↦ ‖G y - a‖ ^ 2) x ≠ 0) ∧
      ContinuousOn Φ (closedBall (G p) ρ) ∧ MapsTo Φ (closedBall (G p) ρ) W ∧
      (∀ v ∈ closedBall (G p) ρ, G (Φ v) = v) ∧ ∀ x ∈ W, Φ (G x) = x := by
  set e := extChartAt I p
  set T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  -- A globally smooth map with the germ of the chart at `p`, composed with `T`.
  obtain ⟨F₀, hF₀⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) p
  obtain ⟨W₀, hW₀e, hW₀, hpW₀⟩ := eventually_nhds_iff.1 hF₀
  set W := W₀ ∩ e.source
  have hW : IsOpen W := hW₀.inter (isOpen_extChartAt_source p)
  have hpW : p ∈ W := ⟨hpW₀, mem_extChartAt_source p⟩
  set G : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ T (F₀ x)
  have hGW (x : M) (hx : x ∈ W) : G x = T (e x) := congrArg T (hW₀e x hx.1)
  set Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M := fun v ↦ e.symm (T.symm v)
  have hΦc : ContinuousOn Φ (T.symm ⁻¹' e.target) :=
    (continuousOn_extChartAt_symm p).comp T.symm.continuous.continuousOn fun _ hv ↦ hv
  have hO := hΦc.isOpen_inter_preimage
    ((isOpen_extChartAt_target p).preimage T.symm.continuous) hW
  have hpO : G p ∈ T.symm ⁻¹' e.target ∩ Φ ⁻¹' W := by
    simp only [mem_inter_iff, mem_preimage, hGW p hpW, ContinuousLinearEquiv.symm_apply_apply, Φ,
      e.left_inv (mem_extChartAt_source p)]
    exact ⟨mem_extChartAt_target p, hpW⟩
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hO (G p) hpO
  have hsub : closedBall (G p) (ρ₀ / 2) ⊆ T.symm ⁻¹' e.target ∩ Φ ⁻¹' W :=
    (closedBall_subset_ball (half_lt_self hρ₀)).trans hball
  refine ⟨G, W, Φ, ρ₀ / 2, T.contDiff.contMDiff.comp (F₀.contMDiff.of_le (by simp)), hW, hpW,
    half_pos hρ₀, fun x hx a hne ↦ ?_, hΦc.mono fun v hv ↦ (hsub hv).1,
    fun v hv ↦ (hsub hv).2, fun v hv ↦ ?_, fun x hx ↦ ?_⟩
  · have heq : (fun y ↦ ‖G y - a‖ ^ 2) =ᶠ[𝓝 x] fun y ↦ ‖T (e y) - a‖ ^ 2 :=
      Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy ↦ by simp only [hGW y hy]
    rw [heq.mvfderiv_eq]
    exact mvfderiv_norm_toEuclidean_extChartAt_sub_sq_ne_zero p hx.2 (by rwa [← hGW x hx])
  · rw [hGW _ (hsub hv).2, e.right_inv (hsub hv).1, ContinuousLinearEquiv.apply_symm_apply]
  · simp only [Φ, hGW x hx, ContinuousLinearEquiv.symm_apply_apply, e.left_inv hx.2]

end EuclideanCoordinates

section EuclideanChart

open Filter
open scoped ContDiff Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- Chart coordinates centred at `q`, read in a Euclidean space: a map `f`, smooth on the chart
domain at `q` and vanishing at `q`, with a left inverse `g` there, such that `g` maps every small
enough ball about `0` continuously into a given neighbourhood of `q`, inside the chart domain, as a
right inverse of `f`. -/
theorem exists_euclideanChart (q : N) :
    ∃ (f : N → EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))
      (g : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) → N),
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞ f
        (chartAt F q).source ∧ f q = 0 ∧ (∀ y ∈ (chartAt F q).source, g (f y) = y) ∧
      ∀ W ∈ 𝓝 q, ∃ r > 0, ContinuousOn g (Metric.ball 0 r) ∧
        ∀ w, ‖w‖ < r → g w ∈ W ∧ g w ∈ (chartAt F q).source ∧ f (g w) = w := by
  set e := chartAt F q
  set ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) → F := fun w ↦ toEuclidean.symm w + e q
  have hψ : Continuous ψ := toEuclidean.symm.continuous.add continuous_const
  refine ⟨fun y ↦ toEuclidean (e y - e q), fun w ↦ e.symm (ψ w),
    (toEuclidean.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      contMDiffOn_chart, by simp, fun y hy ↦ by simp [ψ, e.left_inv hy], fun W hW ↦ ?_⟩
  -- The points of the chart target whose inverse image lies in `W` form a neighbourhood of `e q`.
  have hT : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (ψ 0) := by
    rw [show ψ 0 = e q by simp [ψ]]
    exact inter_mem (e.open_target.mem_nhds (mem_chart_target F q))
      ((e.continuousAt_symm (mem_chart_target F q)).preimage_mem_nhds (by rwa [e.left_inv
        (mem_chart_source F q)]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hψ.continuousAt.preimage_mem_nhds hT)
  have hmem {w} (hw : ‖w‖ < r) : ψ w ∈ e.target ∩ e.symm ⁻¹' W := hball (by simpa using hw)
  refine ⟨r, hr, e.continuousOn_symm.comp hψ.continuousOn fun w hw ↦
    (hmem (mem_ball_zero_iff.1 hw)).1, fun w hw ↦ ⟨(hmem hw).2, e.map_target (hmem hw).1, ?_⟩⟩
  simp [e.right_inv (hmem hw).1, ψ]

end EuclideanChart

end TauCeti.Manifold
