/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.Analysis.Matrix.Ultra.Integral

/-!
# Invariance of local Weyl coordinate gauges

The coordinate gauge at a finite-adelic point is the sup norm after applying the inverse
matrix of the point in the tensor of the weight representations. Right multiplication of the
point by an integral change of basis left multiplies this inverse by the inverse of that
change of basis. The latter preserves the sup norm, including for negative determinant twists.

This is the local gauge invariance used in `New.IsShort.sub_translate` in
[lsernau/grh-lean, New/UpperBound/Size/ShortColumns.lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.DualWeylModule

/-- In a tensor of determinant-twisted Schur representations, left multiplication of the
matrix inputs by changes of basis over the closed unit ball preserves the coordinate sup norm.
In particular one can take the inputs to be the local components of an inverse adelic point. -/
theorem norm_kroneckerPi_schurRep_mulVec_mul_integral {K I : Type*} [SeminormedCommRing K]
    [NormOneClass K] [IsUltrametricDist K] [Fintype I] [DecidableEq I] {n : I → ℕ}
    (μ : I → YoungDiagram) [∀ i, DecidableEq (BoundedSSYT (n i) (μ i))] (e : I → ℤ)
    (u : ∀ i, GL (Fin (n i)) (Subring.unitClosedBall K)) (g : ∀ i, GL (Fin (n i)) K)
    (v : (∀ i, BoundedSSYT (n i) (μ i)) → K) :
    ‖kroneckerPi (fun i ↦ (schurRep (μ i) (e i)
      (map (Subring.unitClosedBall K).subtype (u i) * g i) :
        Matrix (BoundedSSYT (n i) (μ i)) (BoundedSSYT (n i) (μ i)) K)) *ᵥ v‖ =
      ‖kroneckerPi (fun i ↦ (schurRep (μ i) (e i) (g i) :
        Matrix (BoundedSSYT (n i) (μ i)) (BoundedSSYT (n i) (μ i)) K)) *ᵥ v‖ := by
  simp only [map_mul, coe_mul, ← map_schurRep, kroneckerPi_mul, ← mulVec_mulVec]
  exact norm_kroneckerPi_mulVec_map_unitClosedBall (fun i ↦ schurRep (μ i) (e i) (u i)) _

end TauCeti.DualWeylModule
