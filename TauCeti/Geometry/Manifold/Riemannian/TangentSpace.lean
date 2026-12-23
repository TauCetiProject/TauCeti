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
# Euclidean coordinates on Riemannian tangent spaces

`tangentEuclideanEquiv` maps `EuclideanSpace ℝ (Fin n)` isometrically to the Riemannian
tangent space. This identification lets us transfer Euclidean measure and polar coordinates
to tangent spaces for volume comparisons.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle

namespace TauCeti

/-- The linear isometry from Euclidean space of the model dimension to a tangent space,
given by its standard orthonormal basis. -/
def tangentEuclideanEquiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I p :=
  ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr (finrank_tangentSpace p))).repr.symm

end TauCeti
