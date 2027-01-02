/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Tangent spaces as normed spaces for a Riemannian metric

This file records properties of a single tangent space with the norm given by a Riemannian metric.

## Main definitions and results

* `TauCeti.completeSpace_tangentSpace`: a tangent space over a complete model space is complete for
  its Riemannian norm.
* `TauCeti.tangentEuclideanEquiv`: the linear isometry from `EuclideanSpace ℝ (Fin n)` to the
  tangent space, for a model space of finite dimension `n`. This identification lets us transfer
  Euclidean measure and polar coordinates to tangent spaces for volume comparisons.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle

namespace TauCeti

/-- A tangent space over a complete model space is complete for its Riemannian norm. No smoothness
of the atlas is needed, unlike for Mathlib's instance. -/
theorem completeSpace_tangentSpace {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x : M) :
    CompleteSpace (TangentSpace I x) :=
  -- The fibre `TangentSpace I x` is `E` by definition, with the same vector space structure. The
  -- topology of its Riemannian norm is, by construction, the topology of the fibre, which is that
  -- of `E`. So the identity map is a continuous linear equivalence between the two normed spaces.
  let e : E ≃L[ℝ] TangentSpace I x := ContinuousLinearEquiv.refl ℝ E
  (completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).1 inferInstance

/-- The linear isometry from Euclidean space of the model dimension to a tangent space,
given by its standard orthonormal basis. -/
def tangentEuclideanEquiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p :=
  ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr (finrank_tangentSpace p))).repr.symm

end TauCeti
