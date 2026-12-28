/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound
import TauCeti.Geometry.Manifold.Riemannian.LocalContraction

/-!
# Uniform charts along a compact set

Let `Λ` be a compact subset of a Riemannian manifold `M` without boundary. Finitely many extended
charts suffice to give every point `x ∈ Λ` a chart, that of a point `center x`, in which the
estimates used in local arguments hold with constants that do not depend on `x`:

* the differential of the chart at `x` and its inverse are bounded, for a second continuous
  Riemannian metric `g` on `M`, such as a metric adapted to a dynamical system;
* the chart is defined over the ball of a fixed radius around the image of `x`, and is
  bi-Lipschitz there for the distance of `M`;
* the ball of the same radius around `x` in `M` lies in the source of the chart, and the distance of
  the images of `x` and of a point `y` of this ball is at most a constant times that of `x` and `y`.

These data are collected in `TauCeti.Manifold.UniformCharts`, and exist by
`TauCeti.Manifold.nonempty_uniformCharts`. If `h` is a `C¹` map of `M` which maps `Λ` into itself,
its expressions in the charts at `x` and at `h x` are `C¹` near the image of `x`, and their
derivatives are uniformly close to that at the image of `x`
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

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The estimates of `UniformCharts`, on an open neighbourhood of one centre. -/
private theorem exists_open_chart_estimates
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) (p : M) :
    ∃ (K : ℝ≥0) (O : Set M), IsOpen O ∧ p ∈ O ∧ O ⊆ (extChartAt I p).source ∧
      (∀ y ∈ O, ∀ z ∈ O, edist (extChartAt I p y) (extChartAt I p z) ≤ K * edist y z ∧
        edist y z ≤ K * edist (extChartAt I p y) (extChartAt I p z)) ∧
      ∀ y ∈ O, ∀ v : TangentSpace I y,
        ‖mvfderiv I (extChartAt I p) y v‖ ≤ K * √(g.inner y v v) ∧
          √(g.inner y v v) ≤ K * ‖mvfderiv I (extChartAt I p) y v‖ := by
  obtain ⟨K₁, h₁⟩ := g.exists_eventually_norm_mvfderiv_extChartAt_le p
  obtain ⟨U, hpU, hUs, hU, _, _, e, he, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    exists_bilipschitz_chart_ball_inter_range (I := I) h₁
  refine ⟨max K₁ (max C D), U, U.isOpen, hpU, hUs, fun y hy z hz ↦ ⟨?_, ?_⟩, fun y hy v ↦ ⟨?_, ?_⟩⟩
  · have h := hC ⟨y, hy⟩ ⟨z, hz⟩
    rw [Subtype.edist_eq, he, he, Subtype.edist_eq] at h
    exact h.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have h := hD (e ⟨y, hy⟩) (e ⟨z, hz⟩)
    rw [e.symm_apply_apply, e.symm_apply_apply, Subtype.edist_eq, Subtype.edist_eq, he, he] at h
    exact h.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  · exact (hU hy v).1.trans (by gcongr; exact le_max_left _ _)
  · exact (hU hy v).2.trans (by gcongr; exact le_max_left _ _)

/-- **Uniform charts exist.** On a Riemannian manifold without boundary, modelled on a
finite-dimensional space, every compact set has uniform charts, for every continuous Riemannian
metric `g`, which need not be the metric that defines the distance. -/
theorem nonempty_uniformCharts [FiniteDimensional ℝ E] [I.Boundaryless]
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) {Λ : Set M}
    (hΛ : IsCompact Λ) : Nonempty (UniformCharts g Λ) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  choose K O hO hpO hOs hdist hderiv using exists_open_chart_estimates (I := I) g
  choose N hN hpN hNO using fun p ↦ exists_compact_subset (hO p) (hpO p)
  obtain ⟨T, _, hT⟩ := hΛ.elim_nhds_subcover (fun p ↦ interior (N p))
    fun p _ ↦ isOpen_interior.mem_nhds (hpN p)
  -- the centre of `x ∈ Λ` is a point `p` of the finite set `T` with `x ∈ N p`
  have hcenter (x : Λ) : ∃ p ∈ T, (x : M) ∈ N p := by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hT x.property)
    exact ⟨p, hp, interior_subset hxp⟩
  choose c hcT hcN using hcenter
  -- one radius for the finitely many centres
  have hedist (p : M) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ N p, ∀ y,
      edist x y < ENNReal.ofReal ρ → y ∈ O p := by
    obtain ⟨δ, hδ, h⟩ := (hN p).exists_thickening_subset_open (hO p) (hNO p)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ x hx y hy
    refine h ((mem_thickening_iff_exists_edist_lt _ _).2 ⟨x, hx, ?_⟩)
    rw [edist_comm]
    exact hy.trans_le (ENNReal.ofReal_le_ofReal hρ.2.le)
  obtain ⟨ρ, hρ, hρ₀⟩ := (((eventually_all_finite T.finite_toSet).2 fun p _ ↦
    ((hN p).eventually_ball_extChartAt_subset (I := I) (hO p) (hNO p)
      ((hNO p).trans (hOs p))).and (hedist p)).and self_mem_nhdsWithin).exists
  have hK (x : Λ) : K (c x) ≤ T.sup K := Finset.le_sup (hcT x)
  -- the points of the ball are the chart images of points of `O`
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

end Existence

namespace UniformCharts

variable {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)} {Λ : Set M}
  (A : UniformCharts g Λ)

theorem mem_source (x : Λ) : (x : M) ∈ (extChartAt I (A.center x)).source :=
  (A.edist_extChartAt_le x x (by simpa using A.radius_pos)).1

/-- The points of `Λ` with the same centre `p` have their closure in the source of the chart at `p`,
since the points near one of them, at a distance that does not depend on it, lie there. -/
private theorem closure_center_preimage_subset (p : M) :
    closure ((↑) '' (A.center ⁻¹' {p}) : Set M) ⊆ (extChartAt I p).source := fun y hy ↦ by
  obtain ⟨_, ⟨x, rfl, rfl⟩, hxy⟩ :=
    EMetric.mem_closure_iff.1 hy _ (ENNReal.ofReal_pos.2 A.radius_pos)
  rw [edist_comm] at hxy
  exact (A.edist_extChartAt_le x y hxy).1

/-- The estimates of `eventually_norm_fderiv_writtenInCharts_sub_lt` for one pair of charts and a
compact set. -/
private theorem eventually_norm_fderiv_writtenInCharts_sub_lt_of_isCompact [I.Boundaryless]
    {h : M → M} (hh : ContMDiff I I 1 h) {p q : M} {Q : Set M}
    (hQ : IsCompact Q) (hp : Q ⊆ (extChartAt I p).source)
    (hq : MapsTo h Q (extChartAt I q).source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ Q, ∀ a ∈ ball (extChartAt I p x) ρ,
      a ∈ (extChartAt I p).target ∧ h ((extChartAt I p).symm a) ∈ (extChartAt I q).source ∧
        ContDiffAt ℝ 1 (extChartAt I q ∘ h ∘ (extChartAt I p).symm) a ∧
        ‖extChartAt I q (h ((extChartAt I p).symm a)) - extChartAt I q (h x)‖ < ε ∧
        ‖fderiv ℝ (extChartAt I q ∘ h ∘ (extChartAt I p).symm) a -
          fderiv ℝ (extChartAt I q ∘ h ∘ (extChartAt I p).symm) (extChartAt I p x)‖ < ε := by
  have hO : IsOpen ((extChartAt I p).target ∩
      (extChartAt I p).symm ⁻¹' (h ⁻¹' (extChartAt I q).source)) :=
    isOpen_extChartAt_target_inter_preimage
      ((isOpen_extChartAt_source q).preimage hh.continuous) p
  have hG : ContDiffOn ℝ 1 (extChartAt I q ∘ h ∘ (extChartAt I p).symm)
      ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' (h ⁻¹' (extChartAt I q).source)) := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := q)).comp
      (hh.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).mono inter_subset_left))
      fun a ha ↦ ?_)
    rw [mem_preimage, ← extChartAt_source I]
    exact ha.2
  filter_upwards [hG.eventually_forall_norm_fderiv_sub_lt
    (hQ.image_of_continuousOn ((continuousOn_extChartAt p).mono hp)) hO (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(extChartAt I p).map_source (hp hx), ?_⟩
      rw [mem_preimage, (extChartAt I p).left_inv (hp hx)]
      exact hq hx) hε] with ρ hρ x hx a ha
  obtain ⟨haO, h₁, h₂⟩ := hρ _ (mem_image_of_mem _ hx) a ha
  refine ⟨haO.1, haO.2, hG.contDiffAt (hO.mem_nhds haO), ?_, h₂⟩
  simpa only [comp_apply, (extChartAt I p).left_inv (hp hx)] using h₁

/-- **Uniform estimates for a map in uniform charts.** Let `Λ` be compact and let `h` be a `C¹` map
with `h(Λ) ⊆ Λ`. For `ε > 0` and all small `ρ > 0`, for every `x ∈ Λ`, the expression of `h` in the
charts at `x` and at `h x` is defined and `C¹` at the points of the ball of radius `ρ` around the
image of `x`, and its values and derivatives there differ by less than `ε` from those at the image
of `x`. -/
theorem eventually_norm_fderiv_writtenInCharts_sub_lt [I.Boundaryless] {h : M → M}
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
  have hN (p : M) : IsCompact (N p) := hΛ.of_isClosed_subset isClosed_closure
    (closure_minimal (image_subset_iff.2 fun x _ ↦ x.property) hΛ.isClosed)
  have hmem (x : Λ) : (x : M) ∈ N (A.center x) := subset_closure ⟨x, rfl, rfl⟩
  -- it is enough to treat the finitely many pairs of centres
  have key := (eventually_all_finite A.finite_range_center).2 fun p _ ↦
    (eventually_all_finite A.finite_range_center).2 fun q _ ↦
      eventually_norm_fderiv_writtenInCharts_sub_lt_of_isCompact (I := I) (p := p) (q := q)
        (Q := N p ∩ h ⁻¹' N q) hh
        ((hN p).inter_right ((hN q).isClosed.preimage hh.continuous))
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
