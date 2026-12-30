/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.Flow.Parametric
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Dynamics.Flow.Stable.Trapping
import TauCeti.Dynamics.Flow.UniformEntry
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Flow.StableTransversality
import TauCeti.Geometry.Manifold.TangentCone.Parametrization
import TauCeti.Geometry.Manifold.Transversality.Open

/-!
# Transversality of stable and unstable manifolds persists along families

Let `V c` be a family of complete vector fields on a manifold, depending on a parameter `c` in a
finite-dimensional real normed space and jointly `C¹` in `c` and the point. Let `p` and `q` be
hyperbolic zeros of `V c₀` which remain zeros for `c` near `c₀`. If the flow of `V c₀` has a strict
Lyapunov function, transversality of the unstable manifold of `p` and the stable manifold of `q` is
stable under perturbation of `c` in the following sense
(`TauCeti.eventually_forall_span_unstableSet_sup_span_stableSet_eq_top`). Fix compact sets `A` and
`B` containing no other rest point than `p` and `q`, respectively, and times `a` and `b`. If the two
manifolds are transverse for `V c₀` at each point whose orbit lies in `A` up to time `a` and in `B`
from time `b` on, then they are transverse at each such point for `V c`, for all `c` near `c₀`.

Tangent spaces of the stable and unstable sets are spans of tangent cones `TauCeti.mtangentConeAt`,
so that no submanifold structure is part of the statement.

## Outline of the proof

Read in a chart at a hyperbolic zero, the local stable manifolds of the fields `V c` are graphs over
one fixed linear subspace, and these graphs depend `C¹` on `c`
(`ContinuousLinearMap.exists_localStableGraph_contDiffAt_prod_of_contMDiffAt`). They are thus
parametrized by a map `e₂ (c, w)` which is `C¹` in both variables. Likewise, a `C¹` map `e₁ (c, u)`
parametrizes the local unstable manifolds at `p`. The orbits considered enter the domains of these
parametrizations at times which are uniform in the orbit and in `c` near `c₀`
(`Flow.exists_eventually_forall_apply_mem_of_forall_ge`). Up to the flow of `V c`, which preserves
transversality, the points considered are therefore the coincidences
`φ_c^T (e₁ (c, u)) = e₂ (c, w)`, for a fixed time `T` and for `u` and `w` in fixed compact sets.
Transversality of two `C¹` families of maps at a coincidence is an open condition
(`ContMDiffAt.eventually_range_mfderiv_sup_range_mfderiv_eq_top`), and by compactness it holds for
all `c` near `c₀`.

## Main results

* `TauCeti.eventually_forall_span_unstableSet_sup_span_stableSet_eq_top`: transversality along
  confined orbits is an open condition along `C¹` families of vector fields with a
  finite-dimensional parameter space.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 2,
  Section 6, for the dependence of the local manifolds on the field, and Chapter 3.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace TauCeti

/-! ### Points of a local graph

The local stable or unstable manifold of one field at a zero `x₀` is the graph of a map `g` over the
range of a projection `Q`, read in the chart at `x₀`. -/

section Graph

variable {x₀ : M} {Q : E →L[ℝ] E} {g : E → E} {r ρ : ℝ} {b : E} {p : M}

variable (I x₀ Q g) in
/-- The point of the graph of `g` over the range of `Q`, in the chart at `x₀`, with parameter
`Q b`. -/
private noncomputable def graphPoint (b : E) : M :=
  (extChartAt I x₀).symm (extChartAt I x₀ x₀ + (Q b + g (Q b)))

variable [T2Space M] [IsManifold I 1 M] [I.Boundaryless] [CompleteSpace E]
  {v : (x : M) → TangentSpace I x} {S : Set ℝ} {l : Filter ℝ}

variable (I x₀) in
/-- The compact neighbourhood of `x₀` which is a closed ball in the chart at `x₀`. -/
private noncomputable def chartBall (r : ℝ) : Set M :=
  (extChartAt I x₀).symm '' closedBall (extChartAt I x₀ x₀) r

/-- The graph of `g` over the range of `Q` describes the points whose integral curves of `v` stay in
the chart ball of radius `r` around `x₀` during `S`, and these curves tend to `x₀` along `l`. -/
private structure IsConfinedGraph (v : (x : M) → TangentSpace I x) (S : Set ℝ) (l : Filter ℝ)
    (x₀ : M) (Q : E →L[ℝ] E) (r ρ : ℝ) (g : E → E) : Prop where
  proj_eq_zero (z : E) : Q (g z) = 0
  norm_le : ∀ z ∈ range Q ∩ closedBall 0 ρ, ‖z + g z‖ ≤ r
  setOf_eq : {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ v S ∧ γ 0 = p ∧
      MapsTo γ S (chartBall I x₀ r)) ∧ ‖Q (extChartAt I x₀ p - extChartAt I x₀ x₀)‖ ≤ ρ} =
    (fun z ↦ (extChartAt I x₀).symm (extChartAt I x₀ x₀ + (z + g z))) ''
      (range Q ∩ closedBall 0 ρ)
  tendsto (γ : ℝ → M) : IsMIntegralCurveOn γ v S → MapsTo γ S (chartBall I x₀ r) →
    Tendsto γ l (𝓝 x₀)

namespace IsConfinedGraph

omit [T2Space M] [IsManifold I 1 M] [I.Boundaryless] [CompleteSpace E] in
/-- Graph points lie in the domain of the inverse chart. -/
private theorem mem_target (h : IsConfinedGraph v S l x₀ Q r ρ g)
    (hrt : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) (hb : ‖Q b‖ ≤ ρ) :
    extChartAt I x₀ x₀ + (Q b + g (Q b)) ∈ (extChartAt I x₀).target :=
  hrt (add_mem_closedBall_iff_norm.2
    (h.norm_le _ ⟨mem_range_self b, mem_closedBall_zero_iff.2 hb⟩))

omit [T2Space M] [IsManifold I 1 M] [I.Boundaryless] [CompleteSpace E] in
/-- In the chart, the projection `Q` recovers the parameter of a graph point. -/
private theorem proj_graphPoint (h : IsConfinedGraph v S l x₀ Q r ρ g) (hQ : IsIdempotentElem Q)
    (hrt : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) (hb : ‖Q b‖ ≤ ρ) :
    Q (extChartAt I x₀ (graphPoint I x₀ Q g b) - extChartAt I x₀ x₀) = Q b := by
  rw [graphPoint, (extChartAt I x₀).right_inv (h.mem_target hrt hb), add_sub_cancel_left, map_add,
    h.proj_eq_zero, add_zero]
  exact DFunLike.congr_fun hQ.eq b

variable {hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))}
  {hc : IsCompleteVectorField v}

/-- A point with confined orbit is the graph point whose parameter is its projection. -/
private theorem graphPoint_proj (h : IsConfinedGraph v S l x₀ Q r ρ g) (hQ : IsIdempotentElem Q)
    (hrt : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (hp : ∀ t ∈ S, globalFlow v hv hc t p ∈ chartBall I x₀ r)
    (hpρ : ‖Q (extChartAt I x₀ p - extChartAt I x₀ x₀)‖ ≤ ρ) :
    graphPoint I x₀ Q g (Q (extChartAt I x₀ p - extChartAt I x₀ x₀)) = p := by
  obtain ⟨z, ⟨⟨a, rfl⟩, hzρ⟩, hzp⟩ := h.setOf_eq.subset ⟨⟨_,
    (isMIntegralCurve_globalFlow hv hc p).isMIntegralCurveOn S, Flow.map_zero_apply _ _, hp⟩, hpρ⟩
  have ha : graphPoint I x₀ Q g a = p := hzp
  have hQQ : Q (Q a) = Q a := DFunLike.congr_fun hQ.eq a
  rw [← ha, h.proj_graphPoint hQ hrt (mem_closedBall_zero_iff.1 hzρ), graphPoint, hQQ, graphPoint]

/-- The orbits of the graph points tend to `x₀`. -/
private theorem tendsto_graphPoint (h : IsConfinedGraph v S l x₀ Q r ρ g) (hS : IsPreconnected S)
    (h0 : 0 ∈ S) (hl : S ∈ l) (hb : ‖Q b‖ ≤ ρ) :
    Tendsto (fun t ↦ globalFlow v hv hc t (graphPoint I x₀ Q g b)) l (𝓝 x₀) := by
  obtain ⟨⟨γ, hγ, hγ0, hγB⟩, -⟩ := h.setOf_eq.superset
    ⟨Q b, ⟨mem_range_self b, mem_closedBall_zero_iff.2 hb⟩, rfl⟩
  replace hγ0 : γ 0 = graphPoint I x₀ Q g b := hγ0
  rw [← hγ0]
  exact (h.tendsto γ hγ hγB).congr' (eventually_of_mem hl fun t ht ↦
    eqOn_globalFlow_of_isMIntegralCurveOn hv hc hγ hS h0 ht)

/-- Let `W` be the set of points whose orbits tend to `x₀`. If the orbits of the points of `W` near
a graph point `y` are confined, then the tangent space of `W` at `y` lies in the range of the
differential of the parametrization. -/
private theorem span_le (h : IsConfinedGraph v S l x₀ Q r ρ g) (hQ : IsIdempotentElem Q)
    (hrt : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) {W : Set M}
    (hbQ : Q b = b) (hb : ‖b‖ ≤ ρ) (hbW : graphPoint I x₀ Q g b ∈ W)
    (hconf : ∀ᶠ p in 𝓝 (graphPoint I x₀ Q g b), p ∈ W →
      (∀ t ∈ S, globalFlow v hv hc t p ∈ chartBall I x₀ r) ∧
        ‖Q (extChartAt I x₀ p - extChartAt I x₀ x₀)‖ ≤ ρ)
    (hd : MDifferentiableAt 𝓘(ℝ, E) I (graphPoint I x₀ Q g) b) :
    Submodule.span ℝ (mtangentConeAt I W (graphPoint I x₀ Q g b)) ≤
      LinearMap.range
        ((mfderiv 𝓘(ℝ, E) I (graphPoint I x₀ Q g) b).toLinearMap : E →ₗ[ℝ] E) := by
  let ϱ : M → E := fun p ↦ Q (extChartAt I x₀ p - extChartAt I x₀ x₀)
  have hbρ : ‖Q b‖ ≤ ρ := by rwa [hbQ]
  have hy : ϱ (graphPoint I x₀ Q g b) = b := (h.proj_graphPoint hQ hrt hbρ).trans hbQ
  have hsrc : graphPoint I x₀ Q g b ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target (h.mem_target hrt hbρ)
  have hϱ : MDifferentiableAt I 𝓘(ℝ, E) ϱ (graphPoint I x₀ Q g b) :=
    (Q.differentiableAt.comp _ (differentiableAt_id.sub_const _)).mdifferentiableAt.comp _
      (mdifferentiableAt_extChartAt hsrc)
  have key := MDifferentiableAt.span_mtangentConeAt_le_range_mfderiv (J := graphPoint I x₀ Q g)
    (hy.symm ▸ hd) hbW hϱ (eventually_nhdsWithin_iff.2 (hconf.mono fun p hp hpW ↦
      h.graphPoint_proj hQ hrt (hp hpW).1 (hp hpW).2))
  rwa [hy] at key

end IsConfinedGraph

end Graph
/-! ### The local graphs of a family -/

section Family

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {c₀ : Λ} {x₀ : M}
  (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
    (fun p : Λ × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)))
  (hc : ∀ c, IsCompleteVectorField (V c))

/-- Data for the local stable (`S = [0, ∞)`) or unstable (`S = (-∞, 0]`) manifolds of the fields
`V c` at a common zero, for `c` near `c₀`: a map `e : Λ × E → M` which is `C¹` near the compact set
`{c₀} × K` and parametrizes them. Every point whose orbit during `S` stays in `N` is `e (c, b)` for
some `b ∈ K`; the points `e (c, b)` with `b` near `K` lie in the invariant set `W c`; and the
differential of `e (c₀, ·)` reaches the whole tangent space of `W c₀`. -/
private structure IsGraphFamily (S : Set ℝ) (W : Λ → Set M) (c₀ : Λ) (K : Set E) (e : Λ × E → M)
    (N : Set M) : Prop where
  isCompact : IsCompact K
  contMDiffAt : ∀ b ∈ K, ContMDiffAt 𝓘(ℝ, Λ × E) I 1 e (c₀, b)
  exists_eq : ∀ᶠ c in 𝓝 c₀, ∀ p,
    (∀ t ∈ S, globalFlow (V c) (hV.apply_param c) (hc c) t p ∈ N) → ∃ b ∈ K, e (c, b) = p
  eventually_mem : ∀ᶠ c in 𝓝 c₀, ∀ b ∈ K, ∀ᶠ b' in 𝓝 b, e (c, b') ∈ W c
  span_le : ∀ b ∈ K, Submodule.span ℝ (mtangentConeAt I (W c₀) (e (c₀, b))) ≤
    LinearMap.range ((mfderiv 𝓘(ℝ, E) I (fun b ↦ e (c₀, b)) b).toLinearMap : E →ₗ[ℝ] E)

variable {S : Set ℝ} {l : Filter ℝ} {W : Λ → Set M} {Q : E →L[ℝ] E} {r ρ : ℝ} {g : Λ → E → E}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The graph points of a `C¹` family of graphs form a `C¹` family. -/
private theorem contMDiffAt_graphPoint {b : E}
    (hgn : ContDiffAt ℝ 1 (fun p : E × Λ ↦ g p.2 p.1) (Q b, c₀))
    (ht : extChartAt I x₀ x₀ + (Q b + g c₀ (Q b)) ∈ (extChartAt I x₀).target) :
    ContMDiffAt 𝓘(ℝ, Λ × E) I 1 (fun p : Λ × E ↦ graphPoint I x₀ Q (g p.1) p.2) (c₀, b) := by
  have h1 : ContDiffAt ℝ 1 (fun p : Λ × E ↦ (Q p.2, p.1)) (c₀, b) :=
    (Q.contDiff.contDiffAt.comp _ contDiffAt_snd).prodMk contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun p : Λ × E ↦ g p.1 (Q p.2)) (c₀, b) :=
    ContDiffAt.comp (g := fun p : E × Λ ↦ g p.2 p.1) (c₀, b) hgn h1
  have hκ : ContDiffAt ℝ 1 (fun p : Λ × E ↦ extChartAt I x₀ x₀ + (Q p.2 + g p.1 (Q p.2)))
      (c₀, b) := contDiffAt_const.add ((Q.contDiff.contDiffAt.comp _ contDiffAt_snd).add h2)
  exact ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds ht)).comp (c₀, b) hκ.contMDiffAt

/-- **The local graphs near a common zero.** The stable and the unstable case differ in the
half-line `S` of times, the filter `l` and the projection `Q`; the hypotheses are the conclusions of
the graph theorems for families of fields and of Lyapunov trapping for the field at `c₀`. -/
private theorem exists_isGraphFamily (hS : IsPreconnected S) (h0 : 0 ∈ S) (hl : S ∈ l)
    (hW : ∀ c p, p ∈ W c ↔
      Tendsto (fun t ↦ globalFlow (V c) (hV.apply_param c) (hc c) t p) l (𝓝 x₀))
    (hQ : IsIdempotentElem Q) (hr : 0 < r) (hρ : 0 < ρ)
    (hgn : ∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 (fun p : E × Λ ↦ g p.2 p.1) (z, c₀))
    (hg0 : g c₀ 0 = 0) (hrt : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (htrap : ∀ᶠ p in 𝓝 x₀, p ∈ W c₀ →
      ∀ t ∈ S, globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t p ∈ chartBall I x₀ r)
    (hg : ∀ᶠ c in 𝓝 c₀, IsConfinedGraph (V c) S l x₀ Q r ρ (g c)) :
    ∃ (K : Set E) (e : Λ × E → M), ∃ N ∈ 𝓝 x₀, IsGraphFamily hV hc S W c₀ K e N := by
  have hd {b : E} (hb : ‖Q b‖ ≤ ρ) := contMDiffAt_graphPoint (I := I) (x₀ := x₀) (Q := Q)
    (hgn _ (mem_closedBall_zero_iff.2 hb)) (hg.self_of_nhds.mem_target hrt hb)
  have hQs {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ p in 𝓝 x₀, ‖Q (extChartAt I x₀ p - extChartAt I x₀ x₀)‖ < ε :=
    ContinuousAt.eventually_lt (Q.continuous.continuousAt.comp (x := x₀)
      ((continuousAt_extChartAt (I := I) x₀).sub continuousAt_const)).norm continuousAt_const
        (by simpa using hε)
  -- Shrink the parameter ball so that the points of `W c₀` near the graph have confined orbits.
  have he0 : graphPoint I x₀ Q (g c₀) 0 = x₀ := by simp [graphPoint, hg0]
  have hslice {b : E} (hb : ‖Q b‖ ≤ ρ) : ContMDiffAt 𝓘(ℝ, E) I 1 (graphPoint I x₀ Q (g c₀)) b :=
    (hd hb).comp (f := fun b ↦ (c₀, b)) b (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hec : Tendsto (graphPoint I x₀ Q (g c₀)) (𝓝 0) (𝓝 x₀) := by
    simpa only [ContinuousAt, he0] using (hslice (b := 0) (by simpa using hρ.le)).continuousAt
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.1
    (hec.eventually ((hQs hρ).and htrap).eventually_nhds)
  let σ := min (ε / 2) (ρ / 2)
  have hσ : 0 < σ := lt_min (half_pos hε) (half_pos hρ)
  have hσρ : σ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hQb {b : E} (hb : b ∈ range Q ∩ closedBall 0 σ) : Q b = b := by
    obtain ⟨⟨a, rfl⟩, -⟩ := hb
    exact DFunLike.congr_fun hQ.eq a
  have hKρ {b : E} (hb : b ∈ range Q ∩ closedBall 0 σ) : ‖Q b‖ < ρ := by
    rw [hQb hb]
    exact (mem_closedBall_zero_iff.1 hb.2).trans_lt hσρ
  have hmem : ∀ᶠ c in 𝓝 c₀, ∀ b ∈ range Q ∩ closedBall 0 σ,
      ∀ᶠ b' in 𝓝 b, graphPoint I x₀ Q (g c) b' ∈ W c := by
    filter_upwards [hg] with c hgc b hb
    filter_upwards [(Q.continuous.norm.continuousAt (x := b)).eventually_lt continuousAt_const
      (hKρ hb)] with b' hb'
    exact (hW _ _).2 (hgc.tendsto_graphPoint hS h0 hl hb'.le)
  refine ⟨range Q ∩ closedBall 0 σ, fun p ↦ graphPoint I x₀ Q (g p.1) p.2,
    chartBall I x₀ r ∩ {p | ‖Q (extChartAt I x₀ p - extChartAt I x₀ x₀)‖ < σ},
    inter_mem (extChartAt_symm_image_closedBall_mem_nhds hr) (hQs hσ),
    (isCompact_closedBall 0 σ).inter_left (Q : E →ₗ[ℝ] E).range.isClosed_of_finiteDimensional,
    fun b hb ↦ hd (hKρ hb).le, ?_, hmem, fun b hb ↦ ?_⟩
  · filter_upwards [hg] with c hgc p hp
    have hp0 := (hp 0 h0).2
    rw [Flow.map_zero_apply, mem_ofPred_eq] at hp0
    exact ⟨_, ⟨mem_range_self _, mem_closedBall_zero_iff.2 hp0.le⟩,
      hgc.graphPoint_proj hQ hrt (fun t ht ↦ (hp t ht).1) (hp0.le.trans hσρ.le)⟩
  · refine hg.self_of_nhds.span_le (hv := hV.apply_param c₀) (hc := hc c₀) hQ hrt (hQb hb)
      ((mem_closedBall_zero_iff.1 hb.2).trans hσρ.le) (hmem.self_of_nhds b hb).self_of_nhds ?_
      ((hslice (hKρ hb).le).mdifferentiableAt one_ne_zero)
    have hbε : dist b 0 < ε := (mem_closedBall.1 hb.2).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
    filter_upwards [hεg hbε] with p hp hpW using ⟨hp.2 hpW, hp.1.le⟩

variable [FiniteDimensional ℝ Λ] {f : M → ℝ}

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] in
/-- A chart ball on which confined orbits tend to `x₀` contains no other rest point, so its frontier
contains none. -/
private theorem IsConfinedGraph.not_forall_eq_of_mem_frontier {v : (x : M) → TangentSpace I x}
    {hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))}
    {hc : IsCompleteVectorField v} {g : E → E} [l.NeBot] (h : IsConfinedGraph v S l x₀ Q r ρ g)
    (hr : 0 < r) (hrt : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) {p : M}
    (hp : p ∈ frontier (chartBall I x₀ r)) : ¬ ∀ t, globalFlow v hv hc t p = p := fun hfix ↦ by
  have hpB := (isCompact_extChartAt_symm_image_closedBall hrt).isClosed.frontier_subset hp
  have hlim := h.tendsto _ ((isMIntegralCurve_globalFlow hv hc p).isMIntegralCurveOn S)
    fun t _ ↦ (hfix t).symm ▸ hpB
  have hpx : p = x₀ := tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hfix t).symm) hlim
  exact hp.2 (hpx.symm ▸ mem_interior_iff_mem_nhds.2 (extChartAt_symm_image_closedBall_mem_nhds hr))

omit [FiniteDimensional ℝ Λ] in
/-- The local graphs near a common zero, with the trapping hypothesis of `exists_isGraphFamily` in
the form of the Lyapunov trapping theorems: it may assume that no rest point lies on the frontier of
the chart ball, because confined orbits tend to `x₀`. -/
private theorem exists_isGraphFamily_of_trapping [l.NeBot] (hS : IsPreconnected S) (h0 : 0 ∈ S)
    (hl : S ∈ l)
    (hW : ∀ c p, p ∈ W c ↔
      Tendsto (fun t ↦ globalFlow (V c) (hV.apply_param c) (hc c) t p) l (𝓝 x₀))
    (hQ : IsIdempotentElem Q) (hr : 0 < r) (hρ : 0 < ρ)
    (hgn : ∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 (fun p : E × Λ ↦ g p.2 p.1) (z, c₀))
    (hg0 : g c₀ 0 = 0) (hrt : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (htrap : chartBall I x₀ r ∈ 𝓝 x₀ → IsCompact (frontier (chartBall I x₀ r)) →
      (∀ p ∈ frontier (chartBall I x₀ r),
        ¬ ∀ t, globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t p = p) →
      ∀ᶠ p in 𝓝 x₀, p ∈ closure (W c₀) →
        MapsTo (fun t ↦ globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t p) S (chartBall I x₀ r))
    (hg : ∀ᶠ c in 𝓝 c₀, IsConfinedGraph (V c) S l x₀ Q r ρ (g c)) :
    ∃ (K : Set E) (e : Λ × E → M), ∃ N ∈ 𝓝 x₀, IsGraphFamily hV hc S W c₀ K e N := by
  have hBc := isCompact_extChartAt_symm_image_closedBall hrt
  exact exists_isGraphFamily hV hc hS h0 hl hW hQ hr hρ hgn hg0 hrt
    ((htrap (extChartAt_symm_image_closedBall_mem_nhds hr)
      (hBc.of_isClosed_subset isClosed_frontier hBc.isClosed.frontier_subset)
      fun p hp ↦ hg.self_of_nhds.not_forall_eq_of_mem_frontier hr hrt hp).mono
        fun p hp hpW t ht ↦ hp (subset_closure hpW) ht) hg

/-- The local stable manifolds at a common zero, hyperbolic for the field at `c₀`. -/
private theorem exists_isGraphFamily_stableSet
    (hx : ∀ᶠ c in 𝓝 c₀, V c x₀ = 0)
    (hroots : ∀ z : ℂ,
      Polynomial.aeval z (vectorFieldChartDerivative I (V c₀) x₀).charpoly = 0 → z.re ≠ 0)
    (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y ≠ y →
      f (globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y) < f y) :
    ∃ (K : Set E) (e : Λ × E → M), ∃ N ∈ 𝓝 x₀, IsGraphFamily hV hc (Ici 0)
      (fun c ↦ (globalFlow (V c) (hV.apply_param c) (hc c)).stableSet x₀) c₀ K e N := by
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    ContinuousLinearMap.exists_projection_exponential_bounds_of_charpoly
    (vectorFieldChartDerivative I (V c₀) x₀).toContinuousLinearMap hroots
  obtain ⟨x, hx0, δ, hδ, r, hr, ρ, hρ, g, _, -, hball, hgn⟩ :=
    ContinuousLinearMap.exists_localStableGraph_contDiffAt_prod_of_contMDiffAt _ P hs hu hα hP hAP
      le_rfl (hV (c₀, x₀)) hx.self_of_nhds (LinearMap.coe_toContinuousLinearMap _)
  have hg : ∀ᶠ c in 𝓝 c₀, IsConfinedGraph (V c) (Ici 0) atTop x₀ P r ρ (g c) := by
    filter_upwards [ball_mem_nhds c₀ hδ, hx] with c hcδ hcx
    obtain ⟨-, -, -, huniq, -, -, hPg, -, -, hle, hset, -, htend⟩ := hball c hcδ
    rw [← huniq x₀ (mem_extChartAt_source x₀) (mem_ball_self hδ) hcx] at hset htend
    exact ⟨hPg, hle, hset, htend⟩
  obtain ⟨-, -, -, -, -, hg0, -, -, hrt, -⟩ := hball c₀ (mem_ball_self hδ)
  rw [hx0] at hrt
  exact exists_isGraphFamily_of_trapping hV hc isPreconnected_Ici self_mem_Ici (Ici_mem_atTop 0)
    (fun _ _ ↦ Flow.mem_stableSet) hP hr hρ (hgn c₀ (mem_ball_self hδ)) hg0 hrt
    (Flow.eventually_mapsTo_Ici_of_mem_closure_stableSet hf hlt) hg

/-- The local unstable manifolds at a common zero, hyperbolic for the field at `c₀`. -/
private theorem exists_isGraphFamily_unstableSet
    (hx : ∀ᶠ c in 𝓝 c₀, V c x₀ = 0)
    (hroots : ∀ z : ℂ,
      Polynomial.aeval z (vectorFieldChartDerivative I (V c₀) x₀).charpoly = 0 → z.re ≠ 0)
    (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y ≠ y →
      f (globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y) < f y) :
    ∃ (K : Set E) (e : Λ × E → M), ∃ N ∈ 𝓝 x₀, IsGraphFamily hV hc (Iic 0)
      (fun c ↦ (globalFlow (V c) (hV.apply_param c) (hc c)).unstableSet x₀) c₀ K e N := by
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    ContinuousLinearMap.exists_projection_exponential_bounds_of_charpoly
    (vectorFieldChartDerivative I (V c₀) x₀).toContinuousLinearMap hroots
  obtain ⟨x, hx0, δ, hδ, r, hr, ρ, hρ, g, _, -, hball, hgn⟩ :=
    ContinuousLinearMap.exists_localUnstableGraph_contDiffAt_prod_of_contMDiffAt _ P hs hu hα hP hAP
      le_rfl (hV (c₀, x₀)) hx.self_of_nhds (LinearMap.coe_toContinuousLinearMap _)
  have hg : ∀ᶠ c in 𝓝 c₀, IsConfinedGraph (V c) (Iic 0) atBot x₀ (ContinuousLinearMap.id ℝ E - P)
      r ρ (g c) := by
    filter_upwards [ball_mem_nhds c₀ hδ, hx] with c hcδ hcx
    obtain ⟨-, -, -, huniq, -, -, hPg, -, -, hle, hset, -, htend⟩ := hball c hcδ
    rw [← huniq x₀ (mem_extChartAt_source x₀) (mem_ball_self hδ) hcx] at hset htend
    exact ⟨hPg, hle, hset, htend⟩
  obtain ⟨-, -, -, -, -, hg0, -, -, hrt, -⟩ := hball c₀ (mem_ball_self hδ)
  rw [hx0] at hrt
  exact exists_isGraphFamily_of_trapping hV hc isPreconnected_Iic self_mem_Iic (Iic_mem_atBot 0)
    (fun _ _ ↦ Flow.mem_unstableSet) hP.one_sub hr hρ (hgn c₀ (mem_ball_self hδ)) hg0 hrt
    (Flow.eventually_mapsTo_Iic_of_mem_closure_unstableSet hf hlt) hg

/-! ### Transversality of the unstable and stable sets -/

omit [FiniteDimensional ℝ Λ] in
/-- **Transversality of two families of local graphs is an open condition**, for the points `y` of
the first family satisfying a closed condition `C` whose images at time `t` lie on the second. -/
private theorem IsGraphFamily.eventually_range_sup_range_eq_top [CompleteSpace Λ] {S₁ S₂ : Set ℝ}
    {W₁ W₂ : Λ → Set M} {K₁ K₂ : Set E} {e₁ e₂ : Λ × E → M} {N₁ N₂ : Set M}
    (G₁ : IsGraphFamily hV hc S₁ W₁ c₀ K₁ e₁ N₁) (G₂ : IsGraphFamily hV hc S₂ W₂ c₀ K₂ e₂ N₂)
    (hW₁ : IsInvariant (globalFlow (V c₀) (hV.apply_param c₀) (hc c₀)) (W₁ c₀)) (t : ℝ)
    {C : Set (Λ × M)} (hC : IsClosed C)
    (h : ∀ y, (c₀, y) ∈ C → ∀ z, globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y = z →
      Submodule.span ℝ (mtangentConeAt I (W₁ c₀) z) ⊔
        Submodule.span ℝ (mtangentConeAt I (W₂ c₀) z) = ⊤) :
    ∀ᶠ c in 𝓝 c₀, ∀ q ∈ K₁ ×ˢ K₂, (c, e₁ (c, q.1)) ∈ C →
      globalFlow (V c) (hV.apply_param c) (hc c) t (e₁ (c, q.1)) = e₂ (c, q.2) →
      LinearMap.range ((mfderiv 𝓘(ℝ, E) I (fun b ↦ globalFlow (V c) (hV.apply_param c) (hc c) t
          (e₁ (c, b))) q.1).toLinearMap : E →ₗ[ℝ] E) ⊔
        LinearMap.range
          ((mfderiv 𝓘(ℝ, E) I (fun b ↦ e₂ (c, b)) q.2).toLinearMap : E →ₗ[ℝ] E) = ⊤ := by
  refine (G₁.isCompact.prod G₂.isCompact).eventually_forall_of_forall_eventually fun q hq ↦ ?_
  have hd₁ := (contMDiff_globalFlow_param (n := 1) le_rfl hV hc).contMDiffAt.comp (c₀, q.1)
    (contDiffAt_fst.contMDiffAt.prodMk
      ((contMDiffAt_const (c := t)).prodMk (G₁.contMDiffAt q.1 hq.1)))
  have hd₂ := G₂.contMDiffAt q.2 hq.2
  have hp₁ : Tendsto (fun z : Λ × E × E ↦ (z.1, z.2.1)) (𝓝 (c₀, q)) (𝓝 (c₀, q.1)) :=
    (continuous_fst.prodMk continuous_snd.fst).tendsto _
  have hp₂ : Tendsto (fun z : Λ × E × E ↦ (z.1, z.2.2)) (𝓝 (c₀, q)) (𝓝 (c₀, q.2)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  -- Away from the coincidences and from the closed condition there is nothing to prove.
  by_cases hqC : (c₀, e₁ (c₀, q.1)) ∈ C
  swap
  · have hcont : Tendsto (fun z : Λ × E × E ↦ (z.1, e₁ (z.1, z.2.1))) (𝓝 (c₀, q))
        (𝓝 (c₀, e₁ (c₀, q.1))) := (continuous_fst.tendsto (c₀, q)).prodMk_nhds
      ((G₁.contMDiffAt q.1 hq.1).continuousAt.tendsto.comp hp₁)
    filter_upwards [hcont.eventually_mem (hC.isOpen_compl.mem_nhds hqC)] with z hz h' using
      absurd h' hz
  by_cases hqe : globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t (e₁ (c₀, q.1)) = e₂ (c₀, q.2)
  swap
  · filter_upwards [((hd₁.continuousAt.tendsto.comp hp₁).prodMk_nhds
      (hd₂.continuousAt.tendsto.comp hp₂)).eventually_mem
        (isClosed_diagonal.isOpen_compl.mem_nhds hqe)] with z hz _ h' using absurd h' hz
  -- At a coincidence, the graphs reach the tangent spaces, so the differentials span.
  have hslice : MDifferentiableAt 𝓘(ℝ, E) I (fun b ↦ e₁ (c₀, b)) q.1 :=
    ((G₁.contMDiffAt q.1 hq.1).comp (f := fun b ↦ (c₀, b)) q.1
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt one_ne_zero
  have hspan := h _ hqC _ rfl
  have hle₁ := Flow.span_mtangentConeAt_le_range_mfderiv_comp
    (contMDiff_globalFlow_apply (hc c₀) (n := 1) le_rfl (hV.apply_param c₀)) hW₁ t hslice
    (G₁.span_le q.1 hq.1)
  have hle₂ := G₂.span_le q.2 hq.2
  rw [← hqe] at hle₂
  exact (hd₁.eventually_range_mfderiv_sup_range_mfderiv_eq_top hd₂ hqe
    (top_unique (hspan.ge.trans (sup_le_sup hle₁ hle₂)))).mono fun z hz _ hze ↦ hz hze

/-- **Transversality of confined unstable and stable sets persists.** Let `V c` be a family
of complete vector fields on a manifold with a boundaryless finite-dimensional model, depending on a
parameter `c` in a finite-dimensional real normed space and jointly `C¹` in `c` and the point.
Suppose that the flow of `V c₀` has a continuous strict Lyapunov function `f`. Let `p` and `q` be
zeros of `V c` for all `c` near `c₀` at which the linearization of `V c₀` has no eigenvalue on the
imaginary axis, and let `A` and `B` be compact sets containing no rest point of `V c₀` other than
`p` and `q`, respectively. If the unstable set of `p` and the stable set of `q` are transverse for
`V c₀` at every point whose orbit lies in `A` up to time `a` and in `B` from time `b` on, then the
same holds for `V c`, for all `c` near `c₀`. -/
theorem eventually_forall_span_unstableSet_sup_span_stableSet_eq_top {p q : M}
    (hp : ∀ᶠ c in 𝓝 c₀, V c p = 0) (hq : ∀ᶠ c in 𝓝 c₀, V c q = 0)
    (hpA : ∀ z : ℂ,
      Polynomial.aeval z (vectorFieldChartDerivative I (V c₀) p).charpoly = 0 → z.re ≠ 0)
    (hqA : ∀ z : ℂ,
      Polynomial.aeval z (vectorFieldChartDerivative I (V c₀) q).charpoly = 0 → z.re ≠ 0)
    (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y ≠ y →
      f (globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y) < f y)
    {A B : Set M} (hA : IsCompact A) (hB : IsCompact B)
    (hAp : ∀ y ∈ A, (∀ t, globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y = y) → y = p)
    (hBq : ∀ y ∈ B, (∀ t, globalFlow (V c₀) (hV.apply_param c₀) (hc c₀) t y = y) → y = q)
    {a b : ℝ}
    (h : let φ := globalFlow (V c₀) (hV.apply_param c₀) (hc c₀)
      ∀ y, (∀ t ≤ a, φ t y ∈ A) → (∀ t ≥ b, φ t y ∈ B) →
        Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
          Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤) :
    ∀ᶠ c in 𝓝 c₀, let φ := globalFlow (V c) (hV.apply_param c) (hc c)
      ∀ y, (∀ t ≤ a, φ t y ∈ A) → (∀ t ≥ b, φ t y ∈ B) →
        Submodule.span ℝ (mtangentConeAt I (φ.unstableSet p) y) ⊔
          Submodule.span ℝ (mtangentConeAt I (φ.stableSet q) y) = ⊤ := by
  have : CompleteSpace Λ := FiniteDimensional.completeSpace ℝ Λ
  let φ (c : Λ) := globalFlow (V c) (hV.apply_param c) (hc c)
  have hφ : Continuous fun z : Λ × ℝ × M ↦ φ z.1 z.2.1 z.2.2 :=
    (contMDiff_globalFlow_param (n := 1) le_rfl hV hc).continuous
  have hinv (c : Λ) (t : ℝ) (y : M) := Flow.span_mtangentConeAt_apply_sup_eq_top_iff
    (φ := φ c) (contMDiff_globalFlow_apply (hc c) (n := 1) le_rfl (hV.apply_param c))
    ((φ c).isInvariant_unstableSet p) ((φ c).isInvariant_stableSet q) t y
  obtain ⟨K₁, e₁, N₁, hN₁, G₁⟩ := exists_isGraphFamily_unstableSet hV hc hp hpA hf hlt
  obtain ⟨K₂, e₂, N₂, hN₂, G₂⟩ := exists_isGraphFamily_stableSet hV hc hq hqA hf hlt
  -- Confined orbits enter the neighbourhoods described by the local graphs at uniform times.
  obtain ⟨T₁, -, hT₁⟩ := Flow.exists_eventually_forall_apply_mem_of_forall_le (φ := φ) (s₀ := c₀)
    hφ hA hA.isClosed isOpen_interior fun y hy ↦
      Flow.eq_of_forall_apply_mem hf hlt hA hAp hy ▸ mem_interior_iff_mem_nhds.2 hN₁
  obtain ⟨T₂, -, hT₂⟩ := Flow.exists_eventually_forall_apply_mem_of_forall_ge (φ := φ) (s₀ := c₀)
    hφ hB hB.isClosed isOpen_interior fun y hy ↦
      Flow.eq_of_forall_apply_mem hf hlt hB hBq hy ▸ mem_interior_iff_mem_nhds.2 hN₂
  -- The confinement condition, for the point of the orbit at time `a - T₁`, is closed.
  let C : Set (Λ × M) := {z | (∀ t ≤ a, φ z.1 (t - (a - T₁)) z.2 ∈ A) ∧
    ∀ t ≥ b, φ z.1 (t - (a - T₁)) z.2 ∈ B}
  have hC : IsClosed C := Flow.isClosed_setOf_forall_le_apply_mem_and_forall_ge_apply_mem hφ
    hA.isClosed hB.isClosed a b (a - T₁)
  have key := G₁.eventually_range_sup_range_eq_top hV hc G₂ ((φ c₀).isInvariant_unstableSet p)
    (b + T₂ - (a - T₁)) hC ?_
  · filter_upwards [key, hT₁, hT₂, G₁.exists_eq, G₂.exists_eq, G₁.eventually_mem,
      G₂.eventually_mem] with c hkey hT₁c hT₂c hex₁ hex₂ hmem₁ hmem₂
    intro ψ y hyA hyB
    obtain ⟨u, hu, hyu⟩ := hex₁ (ψ (a - T₁) y) fun t ht ↦ by
      rw [← Flow.map_add]
      exact interior_subset (hT₁c y a hyA _ (by linarith [mem_Iic.1 ht]))
    obtain ⟨w, hw, hyw⟩ := hex₂ (ψ (b + T₂) y) fun t ht ↦ by
      rw [← Flow.map_add]
      exact interior_subset (hT₂c y b hyB _ (by linarith [mem_Ici.1 ht]))
    have huw : ψ (b + T₂ - (a - T₁)) (e₁ (c, u)) = e₂ (c, w) := by
      rw [hyu, hyw, ← Flow.map_add, sub_add_cancel]
    have hu' : ∀ᶠ u' in 𝓝 u, ψ (b + T₂ - (a - T₁)) (e₁ (c, u')) ∈ ψ.unstableSet p :=
      (hmem₁ u hu).mono fun _ h ↦ ψ.isInvariant_unstableSet p _ h
    have hle₁ := range_mfderiv_le_span_mtangentConeAt (I := 𝓘(ℝ, E)) (I' := I) hu'
    have hle₂ := range_mfderiv_le_span_mtangentConeAt (I := 𝓘(ℝ, E)) (I' := I) (hmem₂ w hw)
    rw [huw] at hle₁
    rw [← hinv c (b + T₂) y, ← hyw]
    refine top_unique ((hkey (u, w) ⟨hu, hw⟩ ?_ huw).ge.trans (sup_le_sup hle₁ hle₂))
    simp only [C, mem_ofPred_eq, hyu]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;> rw [← Flow.map_add, sub_add_cancel]
    exacts [hyA t ht, hyB t ht]
  · rintro y ⟨hyA, hyB⟩ z rfl
    rw [hinv c₀ _ y, ← hinv c₀ (-(a - T₁)) y]
    refine h _ (fun t ht ↦ ?_) fun t ht ↦ ?_ <;> rw [← Flow.map_add, ← sub_eq_add_neg]
    exacts [hyA t ht, hyB t ht]

end Family

end TauCeti
