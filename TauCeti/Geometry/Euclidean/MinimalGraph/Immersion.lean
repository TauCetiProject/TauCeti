/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Euclidean graphs as minimal immersions

A smooth function `u : E → ℝ` on a finite-dimensional Euclidean space defines the graph
`x ↦ (x, u x)` in the orthogonal product `E × ℝ`. We equip `E` with the pullback of the
Euclidean metric along the graph, `g(v, w) = ⟪v, w⟫ + Du(v) Du(w)`, and call the resulting
Riemannian manifold `TauCeti.MinimalGraph.GraphSurface`; its inclusion into the product is an
isometric immersion.

The graph is minimal exactly when the height function `u` is harmonic for the induced metric
(`TauCeti.MinimalGraph.isMinimalImmersion_inclusion_iff`). Harmonicity of all coordinate
functions characterizes minimality of any isometric immersion into Euclidean space; for a graph
the height alone suffices, because a normal vector of a graph with zero vertical component is
zero.

## Main definitions

* `TauCeti.MinimalGraph.graphMetric`: the metric on `E` induced by the graph of `u`.
* `TauCeti.MinimalGraph.GraphSurface`: `E` with the metric induced by the graph.
* `TauCeti.MinimalGraph.inclusion`: the inclusion of the graph surface into `E × ℝ`.

## Main results

* `TauCeti.MinimalGraph.graphMetric_inner`: the induced metric is `⟪v, w⟫ + Du(v) Du(w)`.
* `TauCeti.MinimalGraph.inner_mfderiv_inclusion`: the inclusion is isometric.
* `TauCeti.MinimalGraph.isMinimalImmersion_inclusion_iff`: the graph is minimal iff its height
  function is harmonic for the induced metric.

## References

* T. H. Colding and W. P. Minicozzi II, *A course in minimal surfaces*, Section 1.1.
-/

public noncomputable section

open Bundle CovariantDerivative Manifold
open scoped ContDiff InnerProductSpace

namespace TauCeti.MinimalGraph

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, P)

/-- The graph of a scalar function in the orthogonal Euclidean product. -/
def graph (u : E → ℝ) (x : E) : P := WithLp.toLp 2 (x, u x)

omit [FiniteDimensional ℝ E] in
/-- A smooth function has a smooth Euclidean graph. -/
theorem contDiff_graph {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (graph u) := by
  exact (contDiff_id.prodMk hu).continuousLinearMap_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
/-- The graph differential keeps the horizontal tangent vector as its first component. -/
theorem fderiv_graph {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x v : E) :
    fderiv ℝ (graph u) x v = WithLp.toLp 2 (v, fderiv ℝ u x v) := by
  change fderiv ℝ (fun y : E ↦
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (y, u y)) x v = _
  have h := ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.hasFDerivAt).comp x
    ((hasFDerivAt_id x).prodMk ((hu.differentiable (by simp) x).hasFDerivAt))
  have heq : (fun y : E ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm (y, u y)) =
      ⇑(WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm ∘
        (fun y : E ↦ (id y, u y)) := rfl
  rw [heq, h.fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Every smooth Euclidean graph is a regular immersion. -/
theorem injective_fderiv_graph {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : E) :
    Function.Injective (fderiv ℝ (graph u) x) := by
  intro v w h
  rw [fderiv_graph hu x v, fderiv_graph hu x w] at h
  exact congrArg WithLp.fst h

/-- The pullback of the Euclidean product metric along a smooth graph. -/
def graphMetric {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContMDiffRiemannianMetric I ∞ E (fun x : E ↦ TangentSpace I x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := ∞) (F := P) (V := fun q : P ↦ TangentSpace J q)).pullback
    (graph u) ((contDiff_graph hu).contMDiff.of_le (by simp)) fun x ↦ by
      rw [mfderiv_eq_fderiv]
      exact (NormedSpace.fromTangentSpace (graph u x)).symm.injective.comp
        ((injective_fderiv_graph hu x).comp (NormedSpace.fromTangentSpace x).injective)

/-- The graph metric is exactly the ambient inner product of the graph differentials. -/
theorem graphMetric_inner_pullback {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : E) (v w : TangentSpace I x) :
    (graphMetric hu).inner x v w =
      inner ℝ (mfderiv I J (graph u) x v) (mfderiv I J (graph u) x w) := by
  unfold graphMetric
  rw [ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- In Euclidean coordinates the graph metric is the flat metric plus the square of the
height differential. -/
theorem graphMetric_inner {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : E) (v w : TangentSpace I x) :
    (graphMetric hu).inner x v w =
      inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) +
        fderiv ℝ u x (NormedSpace.fromTangentSpace x v) *
          fderiv ℝ u x (NormedSpace.fromTangentSpace x w) := by
  rw [graphMetric_inner_pullback]
  refine (TauCeti.Manifold.inner_tangentSpace_vectorSpace (mfderiv I J (graph u) x v)
    (mfderiv I J (graph u) x w)).trans ?_
  rw [mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_graph hu]
  rw [WithLp.prod_inner_apply, Real.inner_apply]

/-- The graph surface equipped with its induced Riemannian metric. -/
abbrev GraphSurface {u : E → ℝ} (hu : ContDiff ℝ ∞ u) := WithMetric (graphMetric hu)

/-- The inclusion of the graph surface into the Euclidean product. -/
def inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : GraphSurface hu) : P :=
  graph u x.ofWithMetric

/-- The graph surface sits in the Euclidean product as the graph of `u`. -/
theorem inclusion_apply {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : GraphSurface hu) :
    inclusion hu x = WithLp.toLp 2 (x.ofWithMetric, u x.ofWithMetric) :=
  (rfl)

/-- Cartesian parameter coordinates of the graph surface. -/
def coordinates {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    GraphSurface hu ≃ₘ^∞⟮I, I⟯ E := WithMetric.diffeomorph (graphMetric hu) ∞

@[simp] theorem coordinates_apply {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphSurface hu) : coordinates hu x = x.ofWithMetric := by
  simp [coordinates, WithMetric.coe_diffeomorph]

/-- The graph surface's tangent vectors in their Cartesian parameter coordinates. -/
def coordinateTangentEquiv {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphSurface hu) : TangentSpace I x ≃L[ℝ] E :=
  ((coordinates hu).mfderivToContinuousLinearEquiv
    (by simp) x).trans (NormedSpace.fromTangentSpace (coordinates hu x))

/-- The Cartesian tangent coordinates come from the actual differential of the parameter
coordinate map. -/
theorem coordinateTangentEquiv_apply {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphSurface hu) (v : TangentSpace I x) :
    coordinateTangentEquiv hu x v =
      NormedSpace.fromTangentSpace x.ofWithMetric
        (mfderiv I I WithMetric.ofWithMetric x v) := by
  rw [coordinateTangentEquiv, ContinuousLinearEquiv.trans_apply]
  have h := DFunLike.congr_fun
    (Diffeomorph.mfderivToContinuousLinearEquiv_coe
      (coordinates hu) (by simp) (x := x)) v
  have he : (coordinates hu : GraphSurface hu → E) = WithMetric.ofWithMetric :=
    funext (coordinates_apply hu)
  rw [he] at h
  rw [coordinates_apply]
  exact congrArg (NormedSpace.fromTangentSpace x.ofWithMetric) h

/-- The derivative of graph inclusion is the derivative of the Cartesian graph composed with
the derivative of the parameter coordinate map. -/
theorem mfderiv_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphSurface hu) :
    mfderiv I J (inclusion hu) x =
      (mfderiv I J (graph u) x.ofWithMetric).comp
        (mfderiv I I WithMetric.ofWithMetric x) :=
  WithMetric.mfderiv_comp_ofWithMetric (graph u) x

/-- In Cartesian coordinates the graph inclusion differential has horizontal component `v`
and vertical component `D u(v)`. -/
theorem fromTangentSpace_mfderiv_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphSurface hu) (v : TangentSpace I x) :
    NormedSpace.fromTangentSpace (inclusion hu x) (mfderiv I J (inclusion hu) x v) =
      WithLp.toLp 2 (coordinateTangentEquiv hu x v,
        fderiv ℝ u x.ofWithMetric (coordinateTangentEquiv hu x v)) := by
  unfold inclusion
  have hcomp : (fun y : GraphSurface hu ↦ graph u y.ofWithMetric) =
      graph u ∘ WithMetric.ofWithMetric := rfl
  rw [hcomp]
  rw [WithMetric.mfderiv_comp_ofWithMetric, coordinateTangentEquiv_apply,
    mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_graph hu]

/-- The inclusion of a smooth graph is smooth. -/
theorem contMDiff_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContMDiff I J ∞ (inclusion hu) :=
  (contDiff_graph hu).contMDiff.comp WithMetric.contMDiff_ofWithMetric

/-- The differential of the inclusion of a smooth graph preserves inner products: the graph
surface carries the metric induced by its inclusion. -/
theorem inner_mfderiv_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : GraphSurface hu)
    (v w : TangentSpace I x) :
    ⟪mfderiv I J (inclusion hu) x v, mfderiv I J (inclusion hu) x w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [WithMetric.inner_def x v w, graphMetric_inner_pullback, mfderiv_inclusion]
  rfl

/-- The vertical coordinate of the Euclidean product. -/
def height : P →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toContinuousLinearMap

/-- The vertical coordinate recovers the defining function on the graph. -/
@[simp] theorem height_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphSurface hu) : height (inclusion hu x) = u x.ofWithMetric := by
  simp [height, inclusion, graph]

omit [FiniteDimensional ℝ E] in
/-- A normal vector to a graph is determined by its vertical component. -/
theorem eq_zero_of_orthogonal_graph_of_height_eq_zero {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : E) (a : P)
    (ha : ∀ v : E, ⟪fderiv ℝ (graph u) x v, a⟫_ℝ = 0)
    (hz : height a = 0) : a = 0 := by
  have hz' : a.snd = 0 := by simpa [height] using hz
  have h := ha a.fst
  rw [fderiv_graph hu, WithLp.prod_inner_apply, Real.inner_apply] at h
  change ⟪a.fst, a.fst⟫_ℝ + fderiv ℝ u x a.fst * a.snd = 0 at h
  rw [hz', mul_zero, add_zero] at h
  have hf : a.fst = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp h
  apply WithLp.ofLp_injective 2
  exact Prod.ext hf hz'

/-- **Minimal graphs.** The graph of a smooth function `u` is a minimal immersion exactly when
`u` is harmonic for the metric induced by the graph. -/
theorem isMinimalImmersion_inclusion_iff {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsMinimalImmersion I (leviCivitaConnection J P) (inclusion hu) ↔
      ∀ x : GraphSurface hu,
        laplaceBeltrami I (fun y : GraphSurface hu ↦ u y.ofWithMetric) x = 0 := by
  have hg (x : GraphSurface hu) (v w : TangentSpace I x) :
      ⟪v, w⟫_ℝ = ⟪mvfderiv I (inclusion hu) x v, mvfderiv I (inclusion hu) x w⟫_ℝ :=
    (inner_mfderiv_inclusion hu x v w).symm
  have hheight : (fun y : GraphSurface hu ↦ u y.ofWithMetric) =
      fun y ↦ ⟪inclusion hu y, WithLp.toLp 2 (0, 1)⟫_ℝ := by
    ext y
    simp [inclusion, graph, WithLp.prod_inner_apply]
  rw [hheight]
  constructor
  · intro h x
    exact congrFun ((isMinimalImmersion_iff_forall_laplaceBeltrami_inner_eq_zero
      ((contMDiff_inclusion hu).of_le (by norm_num)) hg).mp h _) x
  · intro h
    refine ⟨isLeviCivitaConnection_leviCivitaConnection J,
      (contMDiff_inclusion hu).of_le (by norm_num),
      inner_mfderiv_inclusion hu, fun x ↦ ?_⟩
    set T := immersionMeanCurvatureVector («I» := 𝓘(ℝ, E)) (leviCivitaConnection J P)
      (inclusion hu) x
    rcases eq_or_ne (Module.finrank ℝ E) 0 with h0 | h0
    · exact immersionMeanCurvatureVector_eq_zero_of_finrank_eq_zero h0
    have horth (v : E) : ⟪fderiv ℝ (graph u) x.ofWithMetric v,
        NormedSpace.fromTangentSpace (inclusion hu x) T⟫_ℝ = 0 := by
      have hmem : T ∈ orthogonalNormalSpace I J (inclusion hu) x :=
        immersionMeanCurvatureVector_mem
      have hw := mem_orthogonalNormalSpace_iff.mp hmem ((coordinateTangentEquiv hu x).symm v)
      rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace,
        fromTangentSpace_mfderiv_inclusion] at hw
      simp only [ContinuousLinearEquiv.apply_symm_apply] at hw
      rw [fderiv_graph hu]
      exact hw
    have hv : height (NormedSpace.fromTangentSpace (inclusion hu x) T) = 0 := by
      have hΔ := laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector
        (((contMDiff_inclusion hu).of_le (by norm_num)).contMDiffAt)
        (Filter.Eventually.of_forall (hg ·))
        (WithLp.toLp 2 (0, 1)) (x := x)
      rw [h x, eq_comm, mul_eq_zero] at hΔ
      have hT : ⟪(show P from T), WithLp.toLp 2 (0, 1)⟫_ℝ = 0 :=
        hΔ.resolve_left (by exact_mod_cast h0)
      rw [WithLp.prod_inner_apply] at hT
      simp only [inner_zero_right, Real.inner_apply, mul_one, zero_add] at hT
      exact hT
    exact (NormedSpace.fromTangentSpace (inclusion hu x)).injective
      (eq_zero_of_orthogonal_graph_of_height_eq_zero hu x.ofWithMetric _ horth hv)

end TauCeti.MinimalGraph
