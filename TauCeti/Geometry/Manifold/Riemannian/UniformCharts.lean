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
import TauCeti.Analysis.Calculus.ContDiff.NearCompact
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.LocalContraction
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Uniform charts along a compact set

Let `Λ` be a compact subset of a Riemannian manifold `M` without boundary. Finitely many extended
charts suffice to give every point `x ∈ Λ` a chart, that of a point `centre x`, in which the
estimates used in local arguments hold with constants that do not depend on `x`:

* the differential of the chart at `x` and its inverse are bounded, for a second continuous
  Riemannian metric `g` on `M`, such as a metric adapted to a dynamical system;
* the chart is defined over the ball of a fixed radius around the image of `x`, and is
  bi-Lipschitz there for the distance of `M`.

These data are collected in `TauCeti.Manifold.UniformCharts`, and exist by
`TauCeti.Manifold.nonempty_uniformCharts`. If `h` is a `C¹` map of `M` which maps `Λ` into itself,
its expressions in the charts at `x` and at `h x` are `C¹` near the image of `x`, and their
derivatives are uniformly close to that at the image of `x`
(`TauCeti.Manifold.UniformCharts.eventually_transition`).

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
radius of balls on which the inverse charts are defined and bi-Lipschitz. -/
structure UniformCharts (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _))
    (Λ : Set M) where
  /-- The point whose extended chart is used at `x`. -/
  centre : M → M
  /-- A compact set, inside the source of the chart at `p`, containing the points of `Λ` with centre
  `p`. -/
  nbhd : M → Set M
  /-- The bound for the charts. -/
  K : ℝ≥0
  /-- The radius of the balls on which the inverse charts are defined and bi-Lipschitz. -/
  radius : ℝ
  radius_pos : 0 < radius
  finite_image_centre : (centre '' Λ).Finite
  isCompact_nbhd : ∀ x ∈ Λ, IsCompact (nbhd (centre x))
  mem_nbhd : ∀ x ∈ Λ, x ∈ nbhd (centre x)
  nbhd_subset : ∀ x ∈ Λ, nbhd (centre x) ⊆ (extChartAt I (centre x)).source
  norm_mvfderiv_le : ∀ x ∈ Λ, ∀ v : TangentSpace I x,
    ‖mvfderiv I (extChartAt I (centre x)) x v‖ ≤ K * √(g.inner x v v)
  sqrt_inner_le : ∀ x ∈ Λ, ∀ v : TangentSpace I x,
    √(g.inner x v v) ≤ K * ‖mvfderiv I (extChartAt I (centre x)) x v‖
  ball_subset_target : ∀ x ∈ Λ,
    ball (extChartAt I (centre x) x) radius ⊆ (extChartAt I (centre x)).target
  edist_symm_le : ∀ x ∈ Λ, ∀ a ∈ ball (extChartAt I (centre x) x) radius,
    ∀ b ∈ ball (extChartAt I (centre x) x) radius,
      edist ((extChartAt I (centre x)).symm a) ((extChartAt I (centre x)).symm b) ≤ K * edist a b
  edist_le : ∀ x ∈ Λ, ∀ a ∈ ball (extChartAt I (centre x) x) radius,
    ∀ b ∈ ball (extChartAt I (centre x) x) radius,
      edist a b ≤ K * edist ((extChartAt I (centre x)).symm a) ((extChartAt I (centre x)).symm b)
  edist_extChartAt_le : ∀ x ∈ Λ, ∀ y, edist x y < ENNReal.ofReal radius →
    y ∈ (extChartAt I (centre x)).source ∧
      edist (extChartAt I (centre x) x) (extChartAt I (centre x) y) ≤ K * edist x y

section Existence

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace in
/-- Near `p`, the differential of the extended chart at `p` and its inverse are bounded for a
continuous Riemannian metric. -/
private theorem exists_eventually_norm_mvfderiv_extChartAt_le
    (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)) (p : M) :
    ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace I y,
      ‖mvfderiv I (extChartAt I p) y v‖ ≤ K * √(g.inner y v v) ∧
        √(g.inner y v v) ≤ K * ‖mvfderiv I (extChartAt I p) y v‖ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, h₁⟩ := eventually_norm_mfderiv_extChartAt_lt I p
  obtain ⟨D, _, h₂⟩ := eventually_norm_symmL_trivializationAt_lt E (TangentSpace I : M → Type _) p
  have hnorm (y : M) (v : TangentSpace I y) : √(g.inner y v v) = ‖v‖ :=
    (RiemannianMetric.norm_eq_sqrt_inner g.toRiemannianMetric y v).symm
  refine ⟨⟨max C D, hC.le.trans (le_max_left _ _)⟩, ?_⟩
  filter_upwards [h₁, h₂, extChartAt_source_mem_nhds (I := I) p] with y hy₁ hy₂ hy v
  rw [hnorm]
  constructor
  · exact (ContinuousLinearMap.le_of_opNorm_le _ hy₁.le v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · -- the inverse of the differential of the chart is that of the trivialization
    have hinv : (trivializationAt E (TangentSpace I) p).symmL ℝ y
        (mvfderiv I (extChartAt I p) y v) = v := by
      have h := (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ)
        (by simpa using hy) v
      rwa [TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hy)] at h
    calc ‖v‖ = ‖(trivializationAt E (TangentSpace I) p).symmL ℝ y
          (mvfderiv I (extChartAt I p) y v)‖ := by rw [hinv]
      _ ≤ D * ‖mvfderiv I (extChartAt I p) y v‖ := ContinuousLinearMap.le_of_opNorm_le _ hy₂.le _
      _ ≤ max C D * ‖mvfderiv I (extChartAt I p) y v‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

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
  obtain ⟨K₁, h₁⟩ := exists_eventually_norm_mvfderiv_extChartAt_le g p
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

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Around the points of a compact subset `N` of an open set `O` in the source of a chart, the balls
of a small radius, in the chart and in `M`, lie in `O`. -/
private theorem eventually_ball_subset [I.Boundaryless] {p : M} {N O : Set M} (hN : IsCompact N)
    (hO : IsOpen O) (hNO : N ⊆ O) (hOs : O ⊆ (extChartAt I p).source) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ N,
      ball (extChartAt I p x) ρ ⊆ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' O ∧
        ∀ y, edist x y < ENNReal.ofReal ρ → y ∈ O := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := (hN.image_of_continuousOn ((continuousOn_extChartAt p).mono
    (hNO.trans hOs))).exists_thickening_subset_open
      (isOpen_extChartAt_target_inter_preimage (I := I) hO p) (by
        rintro _ ⟨x, hx, rfl⟩
        have hxs := hOs (hNO hx)
        exact ⟨(extChartAt I p).map_source hxs, by
          rw [mem_preimage, (extChartAt I p).left_inv hxs]; exact hNO hx⟩)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hN.exists_thickening_subset_open hO hNO
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with ρ hρ x hx
  refine ⟨fun a ha ↦ h₁ (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx,
    (mem_ball.1 ha).trans (hρ.2.trans_le (min_le_left _ _))⟩), fun y hy ↦ h₂ ?_⟩
  refine (mem_thickening_iff_exists_edist_lt _ _).2 ⟨x, hx, ?_⟩
  rw [edist_comm]
  exact hy.trans_le (ENNReal.ofReal_le_ofReal (hρ.2.le.trans (min_le_right _ _)))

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
  have hcentre (x : M) : ∃ p, x ∈ Λ → p ∈ T ∧ x ∈ N p := by
    by_cases hx : x ∈ Λ
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hT hx)
      exact ⟨p, fun _ ↦ ⟨hp, interior_subset hxp⟩⟩
    · exact ⟨x, fun h ↦ (hx h).elim⟩
  choose c hc using hcentre
  -- one radius for the finitely many centres
  obtain ⟨ρ, hρ, hρ₀⟩ := (((eventually_all_finite T.finite_toSet).2 fun p _ ↦
    eventually_ball_subset (I := I) (hN p) (hO p) (hNO p) (hOs p)).and self_mem_nhdsWithin).exists
  have hK {x : M} (hx : x ∈ Λ) : K (c x) ≤ T.sup K := Finset.le_sup (hc x hx).1
  -- the points of the ball are the chart images of points of `O`
  have hball {x : M} (hx : x ∈ Λ) {a : E} (ha : a ∈ ball (extChartAt I (c x) x) ρ) :
      a ∈ (extChartAt I (c x)).target ∧ (extChartAt I (c x)).symm a ∈ O (c x) :=
    (hρ _ (hc x hx).1 x (hc x hx).2).1 ha
  refine ⟨⟨c, N, T.sup K, ρ, hρ₀, T.finite_toSet.subset (image_subset_iff.2 fun x hx ↦ (hc x hx).1),
    fun x _ ↦ hN _, fun x hx ↦ (hc x hx).2, fun x _ ↦ (hNO _).trans (hOs _),
    fun x hx v ↦ ((hderiv _ x (hNO _ (hc x hx).2) v).1).trans (by gcongr; exact hK hx),
    fun x hx v ↦ ((hderiv _ x (hNO _ (hc x hx).2) v).2).trans (by gcongr; exact hK hx),
    fun x hx a ha ↦ (hball hx ha).1, fun x hx a ha b hb ↦ ?_, fun x hx a ha b hb ↦ ?_,
    fun x hx y hy ↦ ?_⟩⟩
  · have h := (hdist _ _ (hball hx ha).2 _ (hball hx hb).2).2
    rw [(extChartAt I (c x)).right_inv (hball hx ha).1,
      (extChartAt I (c x)).right_inv (hball hx hb).1] at h
    exact h.trans (by gcongr; exact hK hx)
  · have h := (hdist _ _ (hball hx ha).2 _ (hball hx hb).2).1
    rw [(extChartAt I (c x)).right_inv (hball hx ha).1,
      (extChartAt I (c x)).right_inv (hball hx hb).1] at h
    exact h.trans (by gcongr; exact hK hx)
  · have hyO := (hρ _ (hc x hx).1 x (hc x hx).2).2 y hy
    exact ⟨hOs _ hyO, ((hdist _ x (hNO _ (hc x hx).2) y hyO).1).trans (by gcongr; exact hK hx)⟩

end Existence

namespace UniformCharts

variable {g : ContinuousRiemannianMetric E (TangentSpace I : M → Type _)} {Λ : Set M}
  (A : UniformCharts g Λ)

theorem mem_source {x : M} (hx : x ∈ Λ) : x ∈ (extChartAt I (A.centre x)).source :=
  A.nbhd_subset x hx (A.mem_nbhd x hx)

/-- The differential at `x ∈ Λ` of the chart at `x` is invertible. -/
theorem exists_continuousLinearEquiv {x : M} (hx : x ∈ Λ) :
    ∃ J : TangentSpace I x ≃L[ℝ] E,
      ∀ v, J v = mvfderiv I (extChartAt I (A.centre x)) x v := by
  obtain ⟨J, hJ⟩ := isInvertible_mfderiv_extChartAt (A.mem_source hx)
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent space of `E` with `E`
  exact ⟨J.trans (NormedSpace.fromTangentSpace _), fun v ↦
    congrArg (NormedSpace.fromTangentSpace _) (congrArg (· v) hJ)⟩

/-- The estimates of `eventually_transition` for one pair of charts and a compact set. -/
private theorem eventually_transition_of_isCompact [I.Boundaryless] {h : M → M}
    (hh : ContMDiff I I 1 h) {p q : M} {Q : Set M}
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
theorem eventually_transition [I.Boundaryless] {h : M → M}
    (hh : ContMDiff I I 1 h) (hΛ : IsCompact Λ) (hmaps : MapsTo h Λ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ Λ, ∀ a ∈ ball (extChartAt I (A.centre x) x) ρ,
      a ∈ (extChartAt I (A.centre x)).target ∧
      h ((extChartAt I (A.centre x)).symm a) ∈ (extChartAt I (A.centre (h x))).source ∧
      ContDiffAt ℝ 1 (extChartAt I (A.centre (h x)) ∘ h ∘ (extChartAt I (A.centre x)).symm) a ∧
      ‖extChartAt I (A.centre (h x)) (h ((extChartAt I (A.centre x)).symm a)) -
        extChartAt I (A.centre (h x)) (h x)‖ < ε ∧
      ‖fderiv ℝ (extChartAt I (A.centre (h x)) ∘ h ∘ (extChartAt I (A.centre x)).symm) a -
        fderiv ℝ (extChartAt I (A.centre (h x)) ∘ h ∘ (extChartAt I (A.centre x)).symm)
          (extChartAt I (A.centre x) x)‖ < ε := by
  have := I.t1Space M
  -- it is enough to treat the finitely many pairs of centres
  have key := (eventually_all_finite A.finite_image_centre).2 fun p hp ↦
    (eventually_all_finite A.finite_image_centre).2 fun q hq ↦
      eventually_transition_of_isCompact (I := I) (p := p) (q := q)
        (Q := Λ ∩ A.nbhd p ∩ h ⁻¹' A.nbhd q) hh
        (by
          obtain ⟨xp, hxp, rfl⟩ := hp
          obtain ⟨xq, hxq, rfl⟩ := hq
          exact (hΛ.inter (A.isCompact_nbhd xp hxp)).inter_right
            ((A.isCompact_nbhd xq hxq).isClosed.preimage hh.continuous))
        (by
          obtain ⟨xp, hxp, rfl⟩ := hp
          exact fun x hx ↦ A.nbhd_subset xp hxp hx.1.2)
        (by
          obtain ⟨xq, hxq, rfl⟩ := hq
          exact fun x hx ↦ A.nbhd_subset xq hxq hx.2) hε
  filter_upwards [key] with ρ hρ x hx a ha
  exact hρ _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ (hmaps hx)) x
    ⟨⟨hx, A.mem_nbhd x hx⟩, A.mem_nbhd _ (hmaps hx)⟩ a ha

/-- The chain rule for the expression of a map `h` in uniform charts: at the image of `x`, its
derivative is the differential of `h` at `x`, read in the differentials of the charts. -/
theorem fderiv_transition_apply {h : M → M} {x : M} (hx : x ∈ Λ) (hhx : h x ∈ Λ)
    (hh : MDifferentiableAt I I h x)
    (hG : DifferentiableAt ℝ
      (extChartAt I (A.centre (h x)) ∘ h ∘ (extChartAt I (A.centre x)).symm)
      (extChartAt I (A.centre x) x)) (v : TangentSpace I x) :
    fderiv ℝ (extChartAt I (A.centre (h x)) ∘ h ∘ (extChartAt I (A.centre x)).symm)
        (extChartAt I (A.centre x) x) (mvfderiv I (extChartAt I (A.centre x)) x v) =
      mvfderiv I (extChartAt I (A.centre (h x))) (h x) (mfderiv I I h x v) := by
  have h₁ := congrArg (· v) (mfderiv_eq_fderiv_comp_mfderiv_extChartAt
    (f := extChartAt I (A.centre (h x)) ∘ h) (A.mem_source hx) hG)
  have h₂ := mfderiv_comp_apply x
    (mdifferentiableAt_extChartAt (by simpa using A.mem_source hhx)) hh v
  -- `mvfderiv` applied to a vector is `mfderiv` applied to it, up to the identification of the
  -- tangent spaces of `E` with `E`
  exact h₁.symm.trans h₂

end UniformCharts

end TauCeti.Manifold
