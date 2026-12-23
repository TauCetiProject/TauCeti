/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.InnerProductSpace.ProdL2

/-!
# Euclidean graphs as minimal immersions

A smooth function `u : E → ℝ` on a finite-dimensional Euclidean space defines the graph
`x ↦ (x, u x)` in the orthogonal product `E × ℝ`. We equip `E` with the pullback of the
Euclidean metric along the graph, `g(v, w) = ⟪v, w⟫ + Du(v) Du(w)`, and call the resulting
Riemannian manifold `TauCeti.MinimalGraph.GraphHypersurface`; its inclusion into the product is an
isometric immersion.

The graph is minimal exactly when the height function `u` is harmonic for the induced metric
(`TauCeti.MinimalGraph.isMinimalImmersion_inclusion_iff`). Harmonicity of all coordinate
functions characterizes minimality of any isometric immersion into Euclidean space; for a graph
the height alone suffices, because a normal vector of a graph with zero vertical component is
zero.

## Main definitions

* `TauCeti.MinimalGraph.graphMetric`: the metric on `E` induced by the graph of `u`.
* `TauCeti.MinimalGraph.GraphHypersurface`: `E` with the metric induced by the graph.
* `TauCeti.MinimalGraph.inclusion`: the inclusion of the graph hypersurface into `E × ℝ`.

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

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The horizontal and vertical coordinates of the graph point are `x` and `u x`. -/
@[simp] theorem graph_apply (u : E → ℝ) (x : E) : graph u x = WithLp.toLp 2 (x, u x) := by
  rw [graph]

omit [FiniteDimensional ℝ E] in
/-- A smooth function has a smooth Euclidean graph. -/
theorem contDiff_graph {n : ℕ∞ω} {u : E → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (graph u) := by
  exact (contDiff_id.prodMk hu).continuousLinearMap_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
/-- The graph differential keeps the horizontal tangent vector as its first component. -/
theorem fderiv_graph {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (v : E) :
    fderiv ℝ (graph u) x v = WithLp.toLp 2 (v, fderiv ℝ u x v) := by
  unfold graph
  rw [hu.fderiv_graph, ContinuousLinearMap.graphL_apply]

omit [FiniteDimensional ℝ E] in
/-- Every smooth Euclidean graph is a regular immersion. -/
theorem injective_fderiv_graph {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) :
    Function.Injective (fderiv ℝ (graph u) x) := by
  unfold graph
  rw [hu.fderiv_graph]
  exact ContinuousLinearMap.injective_graphL _

/-- The pullback of the Euclidean product metric along a smooth graph. -/
def graphMetric {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContMDiffRiemannianMetric I ∞ E (fun x : E ↦ TangentSpace I x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := ∞) (F := P) (V := fun q : P ↦ TangentSpace J q)).pullback
    (graph u) ((contDiff_graph hu).contMDiff.of_le (by simp)) fun x ↦ by
      rw [mfderiv_eq_fderiv]
      exact (NormedSpace.fromTangentSpace (graph u x)).symm.injective.comp
        ((injective_fderiv_graph (hu.differentiable (by simp) x)).comp
          (NormedSpace.fromTangentSpace x).injective)

/-- The graph metric is exactly the ambient inner product of the graph differentials. -/
theorem graphMetric_inner_eq_inner_mfderiv {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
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
  rw [graphMetric_inner_eq_inner_mfderiv]
  refine (TauCeti.Manifold.inner_tangentSpace_vectorSpace (mfderiv I J (graph u) x v)
    (mfderiv I J (graph u) x w)).trans ?_
  rw [mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_graph (hu.differentiable (by simp) _)]
  rw [WithLp.prod_inner_apply, Real.inner_apply]

/-- The graph hypersurface equipped with its induced Riemannian metric. -/
abbrev GraphHypersurface {u : E → ℝ} (hu : ContDiff ℝ ∞ u) := WithMetric (graphMetric hu)

/-- The inclusion of the graph hypersurface into the Euclidean product. -/
def inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : GraphHypersurface hu) : P :=
  graph u x.ofWithMetric

/-- The graph hypersurface sits in the Euclidean product as the graph of `u`. -/
theorem inclusion_apply {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : GraphHypersurface hu) :
    inclusion hu x = WithLp.toLp 2 (x.ofWithMetric, u x.ofWithMetric) :=
  (rfl)

/-- The derivative of graph inclusion is the graph derivative composed with the derivative
of the underlying-coordinate map. -/
theorem mfderiv_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphHypersurface hu) :
    mfderiv I J (inclusion hu) x =
      (mfderiv I J (graph u) x.ofWithMetric).comp
        (mfderiv I I WithMetric.ofWithMetric x) :=
  WithMetric.mfderiv_comp_ofWithMetric (graph u) x

/-- In Cartesian coordinates the graph inclusion differential has horizontal component `v`
and vertical component `D u(v)`. -/
theorem fromTangentSpace_mfderiv_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphHypersurface hu) (v : TangentSpace I x) :
    NormedSpace.fromTangentSpace (inclusion hu x) (mfderiv I J (inclusion hu) x v) =
      WithLp.toLp 2 (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric v,
        fderiv ℝ u x.ofWithMetric (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric v)) := by
  rw [mfderiv_inclusion]
  erw [ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_apply]
  -- The model tangent vector is the same on the two copies of the parameter space.
  let v' : TangentSpace I x.ofWithMetric := v
  change NormedSpace.fromTangentSpace (graph u x.ofWithMetric)
    (mfderiv I J (graph u) x.ofWithMetric v') =
      WithLp.toLp 2 (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric v',
        fderiv ℝ u x.ofWithMetric (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric v'))
  rw [mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_graph (hu.differentiable (by simp) _)]

/-- The inclusion of a smooth graph is smooth. -/
theorem contMDiff_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContMDiff I J ∞ (inclusion hu) :=
  (contDiff_graph hu).contMDiff.comp WithMetric.contMDiff_ofWithMetric

/-- The differential of the inclusion of a smooth graph preserves inner products: the graph
surface carries the metric induced by its inclusion. -/
theorem inner_mfderiv_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : GraphHypersurface hu)
    (v w : TangentSpace I x) :
    ⟪mfderiv I J (inclusion hu) x v, mfderiv I J (inclusion hu) x w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [WithMetric.inner_def x v w, graphMetric_inner_eq_inner_mfderiv, mfderiv_inclusion]
  rfl

/-- The first coordinate of the graph inclusion is the parameter. -/
@[simp] theorem fst_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphHypersurface hu) : (inclusion hu x).fst = x.ofWithMetric := by
  rw [inclusion_apply, WithLp.toLp_fst]

/-- The second coordinate of the graph inclusion is the defining function. -/
@[simp] theorem snd_inclusion {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : GraphHypersurface hu) : (inclusion hu x).snd = u x.ofWithMetric := by
  rw [inclusion_apply, WithLp.toLp_snd]

omit [FiniteDimensional ℝ E] in
/-- A normal vector to a graph is determined by its vertical component. -/
theorem eq_zero_of_forall_inner_fderiv_graph_eq_zero_of_snd_eq_zero {u : E → ℝ}
    {x : E} (hu : DifferentiableAt ℝ u x) (a : P)
    (ha : ∀ v : E, ⟪fderiv ℝ (graph u) x v, a⟫_ℝ = 0)
    (hz : a.snd = 0) : a = 0 := by
  have h := ha a.fst
  rw [fderiv_graph hu, WithLp.prod_inner_apply, Real.inner_apply] at h
  rw [show a.ofLp.2 = 0 from hz, mul_zero, add_zero] at h
  have hf : a.fst = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp h
  apply WithLp.ofLp_injective 2
  exact Prod.ext hf hz

/-- **Minimal graphs.** The graph of a smooth function `u` is a minimal immersion exactly when
`u` is harmonic for the metric induced by the graph. -/
theorem isMinimalImmersion_inclusion_iff {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsMinimalImmersion I (leviCivitaConnection J P) (inclusion hu) ↔
      ∀ x : GraphHypersurface hu,
        laplaceBeltrami I (fun y : GraphHypersurface hu ↦ u y.ofWithMetric) x = 0 := by
  have hg (x : GraphHypersurface hu) (v w : TangentSpace I x) :
      ⟪v, w⟫_ℝ = ⟪mvfderiv I (inclusion hu) x v, mvfderiv I (inclusion hu) x w⟫_ℝ := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, ← inner_tangentSpace_vectorSpace]
    exact (inner_mfderiv_inclusion hu x v w).symm
  have hheight : (fun y : GraphHypersurface hu ↦ u y.ofWithMetric) =
      fun y ↦ ⟪inclusion hu y, WithLp.toLp 2 (0, 1)⟫_ℝ := by
    ext y
    rw [WithLp.inner_toLp_zero_one_right, snd_inclusion]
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
      let v' : TangentSpace I x :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.ofWithMetric).symm v
      have hw := mem_orthogonalNormalSpace_iff.mp hmem v'
      rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace,
        fromTangentSpace_mfderiv_inclusion] at hw
      simp only [v', ContinuousLinearEquiv.apply_symm_apply] at hw
      rw [fderiv_graph (hu.differentiable (by simp) _)]
      exact hw
    have hv : (NormedSpace.fromTangentSpace (inclusion hu x) T).snd = 0 := by
      have hΔ := laplaceBeltrami_inner_eq_finrank_mul_inner_immersionMeanCurvatureVector
        (((contMDiff_inclusion hu).of_le (by norm_num)).contMDiffAt)
        (Filter.Eventually.of_forall (hg ·))
        (WithLp.toLp 2 (0, 1)) (x := x)
      rw [h x, eq_comm, mul_eq_zero] at hΔ
      have hT : ⟪NormedSpace.fromTangentSpace (inclusion hu x) T, WithLp.toLp 2 (0, 1)⟫_ℝ = 0 :=
        hΔ.resolve_left (by exact_mod_cast h0)
      rw [WithLp.inner_toLp_zero_one_right] at hT
      exact hT
    exact (NormedSpace.fromTangentSpace (inclusion hu x)).injective
      (eq_zero_of_forall_inner_fderiv_graph_eq_zero_of_snd_eq_zero
        (hu.differentiable (by simp) x.ofWithMetric) _ horth hv)

end TauCeti.MinimalGraph
