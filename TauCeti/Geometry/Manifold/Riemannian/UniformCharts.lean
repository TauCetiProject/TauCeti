/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.ExtChartAt.Lipschitz
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.LocalContraction

/-!
# Uniform charts along a compact set

Let `Λ` be a compact subset of the interior `I.interior M` of a `C¹` manifold `M`. Finitely many
extended charts suffice to give every point `x ∈ Λ` a chart, that of a point `center x`, in which
the estimates used in local arguments hold with constants that do not depend on `x`:

* the differential of the chart at `x` and its inverse are bounded, for a second continuous
  Riemannian metric `g` on `M`, such as a metric adapted to a dynamical system;
* the chart is defined over the ball of a fixed radius around the image of `x`, and is
  bi-Lipschitz there for the distance of `M`;
* the ball of the same radius around `x` in `M` lies in the source of the chart, and the distance of
  the images of `x` and of a point `y` of this ball is at most a constant times that of `x` and `y`.

These data are collected in `TauCeti.Manifold.UniformCharts`, and exist by
`TauCeti.Manifold.nonempty_uniformCharts` (for the Riemannian distance) or
`TauCeti.Manifold.nonempty_uniformCharts_of_locallyBiLipschitz` (for any extended pseudometric
satisfying `ModelWithCorners.LocallyBiLipschitzExtChart`). If `h` is a `C¹` map of `M` which maps
`Λ` into itself, its expressions in the charts at `x` and at `h x` are `C¹` near the image of `x`,
and their derivatives are uniformly close to that at the image of `x`
(`TauCeti.Manifold.UniformCharts.eventually_norm_fderiv_writtenInCharts_sub_lt`).

The chart `chartAt H x` at `x` itself has no such uniformity, since it need not depend on `x` in any
regular way.
-/

public section

open Bundle Filter Function Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Charts at the points of a set `Λ`, taken from finitely many extended charts, with uniform
constants: `K` bounds the differentials of the charts and their inverses for the metric `g`, and
the Lipschitz constants of the charts and their inverses for the distance of `M`; `radius` is the
radius of balls in `E` on which the inverse charts are defined and bi-Lipschitz, and of balls in `M`
around the points `x` which lie in the source of the chart at `x`, with a Lipschitz bound for the
distances to `x`. -/
@[ext]
structure UniformCharts (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (Λ : Set M) where
  /-- The point whose extended chart is used at `x`. -/
  center : Λ → M
  /-- The bound for the charts. -/
  K : ℝ≥0
  /-- The radius of the balls in `E`, around the images of the points `x`, on which the inverse
  charts are defined and bi-Lipschitz, and of the balls in `M`, around the points `x`, which lie in
  the sources of the charts. -/
  radius : ℝ
  radius_pos : 0 < radius
  finite_range_center : (range center).Finite
  norm_mvfderiv_le : ∀ (x : Λ) (v : TangentSpace I (x : M)),
    ‖mvfderiv I (extChartAt I (center x)) (x : M) v‖ ≤ K * √(g.inner x v v)
  sqrt_inner_le : ∀ (x : Λ) (v : TangentSpace I (x : M)),
    √(g.inner x v v) ≤ K * ‖mvfderiv I (extChartAt I (center x)) (x : M) v‖
  ball_subset_target : ∀ x : Λ,
    ball (extChartAt I (center x) x) radius ⊆ (extChartAt I (center x)).target
  edist_symm_le : ∀ x : Λ, ∀ a ∈ ball (extChartAt I (center x) x) radius,
    ∀ b ∈ ball (extChartAt I (center x) x) radius,
      edist ((extChartAt I (center x)).symm a) ((extChartAt I (center x)).symm b) ≤ K * edist a b
  edist_le : ∀ x : Λ, ∀ a ∈ ball (extChartAt I (center x) x) radius,
    ∀ b ∈ ball (extChartAt I (center x) x) radius,
      edist a b ≤ K * edist ((extChartAt I (center x)).symm a) ((extChartAt I (center x)).symm b)
  edist_extChartAt_le : ∀ (x : Λ) (y : M), edist (x : M) y < ENNReal.ofReal radius →
    y ∈ (extChartAt I (center x)).source ∧
      edist (extChartAt I (center x) x) (extChartAt I (center x) y) ≤ K * edist (x : M) y

section Existence

/-- Construct uniform charts from pointwise open neighbourhoods on which each extended chart is
bi-Lipschitz for the ambient extended distance and has bounded differential for `g`. -/
private theorem nonempty_uniformCharts_of_exists_open
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) {Λ : Set M}
    (hΛ : IsCompact Λ) (hΛint : Λ ⊆ I.interior M)
    (hloc : ∀ p : M, ∃ (K : ℝ≥0) (O : Set M), IsOpen O ∧ p ∈ O ∧ O ⊆ (extChartAt I p).source ∧
      (∀ y ∈ O, ∀ z ∈ O, edist (extChartAt I p y) (extChartAt I p z) ≤ K * edist y z ∧
        edist y z ≤ K * edist (extChartAt I p y) (extChartAt I p z)) ∧
      ∀ y ∈ O, ∀ v : TangentSpace I y,
        ‖mvfderiv I (extChartAt I p) y v‖ ≤ K * √(g.inner y v v) ∧
          √(g.inner y v v) ≤ K * ‖mvfderiv I (extChartAt I p) y v‖) :
    Nonempty (UniformCharts g Λ) := by
  choose K O hO hpO hOs hdist hderiv using hloc
  obtain ⟨T, hT⟩ := hΛ.elim_finite_subcover O hO fun p _ ↦ mem_iUnion.2 ⟨p, hpO p⟩
  obtain ⟨N, hN, hNO, hΛeq⟩ := hΛ.finite_compact_cover T O (fun p _ ↦ hO p) hT
  have hNint (p : M) (hp : p ∈ T) : N p ⊆ I.interior M :=
    (subset_biUnion_of_mem hp).trans (hΛeq.symm.subset.trans hΛint)
  have hcenter (x : Λ) : ∃ p ∈ T, (x : M) ∈ N p := by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hΛeq.subset x.property)
    exact ⟨p, hp, hxp⟩
  choose c hcT hcN using hcenter
  have hedist (p : M) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ N p, ∀ y,
      edist x y < ENNReal.ofReal ρ → y ∈ O p := by
    obtain ⟨δ, hδ, h⟩ := (hN p).exists_thickening_subset_open (hO p) (hNO p)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ x hx y hy
    refine h ((mem_thickening_iff_exists_edist_lt _ _).2 ⟨x, hx, ?_⟩)
    rw [edist_comm]
    exact hy.trans_le (ENNReal.ofReal_le_ofReal hρ.2.le)
  obtain ⟨ρ, hρ, hρ₀⟩ := (((eventually_all_finite T.finite_toSet).2 fun p hp ↦
    ((hN p).eventually_ball_extChartAt_subset (I := I) (hO p) (hNO p)
      ((hNO p).trans (hOs p)) fun x hx ↦
        (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H p)
          (extChartAt_source I p ▸ (hNO p).trans (hOs p) hx)).1 (hNint p hp hx)).and
      (hedist p)).and self_mem_nhdsWithin).exists
  have hK (x : Λ) : K (c x) ≤ T.sup K := Finset.le_sup (hcT x)
  have hball (x : Λ) {a : E} (ha : a ∈ ball (extChartAt I (c x) x) ρ) :
      a ∈ (extChartAt I (c x)).target ∧ (extChartAt I (c x)).symm a ∈ O (c x) :=
    (hρ _ (hcT x)).1 x (hcN x) ha
  refine ⟨⟨c, T.sup K, ρ, hρ₀, T.finite_toSet.subset (range_subset_iff.2 hcT),
    fun x v ↦ ((hderiv _ x (hNO _ (hcN x)) v).1).trans (by gcongr; exact hK x),
    fun x v ↦ ((hderiv _ x (hNO _ (hcN x)) v).2).trans (by gcongr; exact hK x),
    fun x a ha ↦ (hball x ha).1, fun x a ha b hb ↦ ?_, fun x a ha b hb ↦ ?_,
    fun x y hy ↦ ?_⟩⟩
  · have h := (hdist _ _ (hball x ha).2 _ (hball x hb).2).2
    rw [(extChartAt I (c x)).right_inv (hball x ha).1,
      (extChartAt I (c x)).right_inv (hball x hb).1] at h
    exact h.trans (by gcongr; exact hK x)
  · have h := (hdist _ _ (hball x ha).2 _ (hball x hb).2).1
    rw [(extChartAt I (c x)).right_inv (hball x ha).1,
      (extChartAt I (c x)).right_inv (hball x hb).1] at h
    exact h.trans (by gcongr; exact hK x)
  · have hyO := (hρ _ (hcT x)).2 x (hcN x) y hy
    exact ⟨hOs _ hyO, ((hdist _ x (hNO _ (hcN x)) y hyO).1).trans (by gcongr; exact hK x)⟩

/-- **Uniform charts exist.** On a Riemannian manifold, every compact subset of `I.interior M` has
uniform charts, for every continuous Riemannian metric `g`, which need not be the metric that
defines the distance. -/
theorem nonempty_uniformCharts
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) {Λ : Set M}
    (hΛ : IsCompact Λ) (hΛint : Λ ⊆ I.interior M) : Nonempty (UniformCharts g Λ) :=
  nonempty_uniformCharts_of_exists_open g hΛ hΛint
    g.exists_extChartAt_bilipschitz_and_norm_mvfderiv_le

/-- **Uniform charts exist from local bi-Lipschitz chart comparison.** On a `C¹` manifold equipped
with an extended pseudometric satisfying `I.LocallyBiLipschitzExtChart M`, every compact subset of
`I.interior M` has uniform charts for every continuous Riemannian metric `g`. -/
theorem nonempty_uniformCharts_of_locallyBiLipschitz (hloc : I.LocallyBiLipschitzExtChart M)
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) {Λ : Set M}
    (hΛ : IsCompact Λ) (hΛint : Λ ⊆ I.interior M) : Nonempty (UniformCharts g Λ) := by
  refine nonempty_uniformCharts_of_exists_open g hΛ hΛint fun p ↦ ?_
  obtain ⟨W, hWo, hpW, hWs, C, hCpos, hbi⟩ := hloc.exists_open (mem_extChartAt_source p)
  obtain ⟨K₁, h₁⟩ := g.exists_eventually_norm_mvfderiv_extChartAt_le p
  obtain ⟨U₁, hU₁sub, hU₁o, hpU₁⟩ := _root_.mem_nhds_iff.1 h₁
  refine ⟨max K₁ C.toNNReal, U₁ ∩ W, hU₁o.inter hWo, ⟨hpU₁, hpW⟩, inter_subset_right.trans hWs,
    fun y hy z hz ↦ ?_, fun y hy v ↦ ?_⟩
  · have hKC : ENNReal.ofReal C ≤ (max K₁ C.toNNReal : ℝ≥0) := by
      rw [ENNReal.ofReal]
      exact ENNReal.coe_le_coe.2 (le_max_right K₁ C.toNNReal)
    obtain ⟨hlo, hup⟩ := hbi y hy.2 z hz.2
    have hnorm_edist : ENNReal.ofReal ‖extChartAt I p y - extChartAt I p z‖ =
        edist (extChartAt I p y) (extChartAt I p z) := by
      rw [edist_dist, dist_eq_norm]
    rw [ENNReal.ofReal_mul' (norm_nonneg _), ENNReal.ofReal_inv_of_pos hCpos,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hCpos).ne' ENNReal.ofReal_ne_top,
      hnorm_edist] at hlo
    rw [ENNReal.ofReal_mul hCpos.le, hnorm_edist] at hup
    exact ⟨hlo.trans (by gcongr), hup.trans (by gcongr)⟩
  · exact ⟨(hU₁sub hy.1 v).1.trans (by gcongr; exact le_max_left _ _),
      (hU₁sub hy.1 v).2.trans (by gcongr; exact le_max_left _ _)⟩

end Existence

namespace UniformCharts

variable {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)} {Λ : Set M}
  (A : UniformCharts g Λ)

theorem mem_source (x : Λ) : (x : M) ∈ (extChartAt I (A.center x)).source :=
  (A.edist_extChartAt_le x x (by simpa using A.radius_pos)).1

include A in
/-- Every point covered by uniform charts is an interior point of the manifold. -/
theorem isInteriorPoint (x : Λ) : I.IsInteriorPoint (x : M) :=
  (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H (A.center x))
    (extChartAt_source I (A.center x) ▸ A.mem_source x)).2
    (interior_maximal (A.ball_subset_target x) isOpen_ball (mem_ball_self A.radius_pos))

/-- The points of `Λ` with the same centre `p` have their closure in the source of the chart at `p`,
since the points near one of them, at a distance that does not depend on it, lie there. -/
private theorem closure_center_preimage_subset (p : M) :
    closure ((↑) '' (A.center ⁻¹' {p}) : Set M) ⊆ (extChartAt I p).source := fun y hy ↦ by
  obtain ⟨_, ⟨x, rfl, rfl⟩, hxy⟩ :=
    EMetric.mem_closure_iff.1 hy _ (ENNReal.ofReal_pos.2 A.radius_pos)
  rw [edist_comm] at hxy
  exact (A.edist_extChartAt_le x y hxy).1

/-- **Uniform estimates for a map in uniform charts.** Let `Λ` be compact and let `h` be a `C¹` map
with `h(Λ) ⊆ Λ`. For `ε > 0` and all small `ρ > 0`, for every `x ∈ Λ`, the expression of `h` in the
charts at `x` and at `h x` is defined and `C¹` at the points of the ball of radius `ρ` around the
image of `x`, and its values and derivatives there differ by less than `ε` from those at the image
of `x`. -/
theorem eventually_norm_fderiv_writtenInCharts_sub_lt {h : M → M}
    (hh : ContMDiff I I 1 h) (hΛ : IsCompact Λ) (hmaps : MapsTo h Λ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x : Λ, ∀ a ∈ ball (extChartAt I (A.center x) x) ρ,
      let q := A.center ⟨h x, hmaps x.property⟩
      a ∈ (extChartAt I (A.center x)).target ∧
      h ((extChartAt I (A.center x)).symm a) ∈ (extChartAt I q).source ∧
      ContDiffAt ℝ 1 (extChartAt I q ∘ h ∘ (extChartAt I (A.center x)).symm) a ∧
      ‖extChartAt I q (h ((extChartAt I (A.center x)).symm a)) - extChartAt I q (h x)‖ < ε ∧
      ‖fderiv ℝ (extChartAt I q ∘ h ∘ (extChartAt I (A.center x)).symm) a -
        fderiv ℝ (extChartAt I q ∘ h ∘ (extChartAt I (A.center x)).symm)
          (extChartAt I (A.center x) x)‖ < ε := by
  have := I.t1Space M
  -- the closure of the set of points of `Λ` with centre `p`
  let N (p : M) : Set M := closure ((↑) '' (A.center ⁻¹' {p}))
  have hNsub (p : M) : N p ⊆ Λ :=
    closure_minimal (image_subset_iff.2 fun x _ ↦ x.property) hΛ.isClosed
  have hN (p : M) : IsCompact (N p) := hΛ.of_isClosed_subset isClosed_closure (hNsub p)
  have hΛint : Λ ⊆ I.interior M := fun x hx ↦ A.isInteriorPoint ⟨x, hx⟩
  have hmem (x : Λ) : (x : M) ∈ N (A.center x) := subset_closure ⟨x, rfl, rfl⟩
  -- it is enough to treat the finitely many pairs of centres
  have key := (eventually_all_finite A.finite_range_center).2 fun p _ ↦
    (eventually_all_finite A.finite_range_center).2 fun q _ ↦
      ((hN p).inter_right
        ((hN q).isClosed.preimage hh.continuous)).eventually_norm_fderiv_writtenInCharts_sub_lt
        (inter_subset_left.trans ((hNsub p).trans hΛint)) isOpen_univ (subset_univ _) hh.contMDiffOn
        (p := p) (q := q)
        (inter_subset_left.trans (A.closure_center_preimage_subset p))
        (fun _ hx ↦ A.closure_center_preimage_subset q hx.2) hε
  filter_upwards [key] with ρ hρ x a ha
  exact hρ _ (mem_range_self x) _ (mem_range_self _) x
    ⟨hmem x, hmem ⟨h x, hmaps x.property⟩⟩ a ha

/-- The chain rule for the expression of a map `h` in uniform charts: at the image of `x`, its
derivative is the differential of `h` at `x`, read in the differentials of the charts. -/
theorem fderiv_writtenInCharts_apply {h : M → M} {x : Λ} (hhx : h x ∈ Λ)
    (hh : MDifferentiableAt I I h x)
    (hG : DifferentiableAt ℝ
      (extChartAt I (A.center ⟨h x, hhx⟩) ∘ h ∘ (extChartAt I (A.center x)).symm)
      (extChartAt I (A.center x) x)) (v : TangentSpace I (x : M)) :
    fderiv ℝ (extChartAt I (A.center ⟨h x, hhx⟩) ∘ h ∘ (extChartAt I (A.center x)).symm)
        (extChartAt I (A.center x) x) (mvfderiv I (extChartAt I (A.center x)) (x : M) v) =
      mvfderiv I (extChartAt I (A.center ⟨h x, hhx⟩)) (h x) (mfderiv I I h x v) := by
  have hev : (extChartAt I (A.center ⟨h x, hhx⟩) ∘ h ∘ (extChartAt I (A.center x)).symm) ∘
      extChartAt I (A.center x) =ᶠ[𝓝 (x : M)] extChartAt I (A.center ⟨h x, hhx⟩) ∘ h := by
    filter_upwards [extChartAt_source_mem_nhds' (A.mem_source x)] with y hy
    simp only [comp_apply, (extChartAt I (A.center x)).left_inv hy]
  rw [← mvfderiv_comp_apply_of_differentiableAt hG
      (mdifferentiableAt_extChartAt (by simpa using A.mem_source x)), hev.mvfderiv_eq,
    mvfderiv_comp_apply (x : M)
      (mdifferentiableAt_extChartAt (by simpa using A.mem_source ⟨h x, hhx⟩)) hh]

end UniformCharts

end TauCeti.Manifold
