/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.Normed.Module.Bases.CoordinateLattice
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Determinants of lattice-preserving orthogonal compressions

An auxiliary map that clears the compression into the coordinate lattice supplies a determinant
bound for the compression, in terms of the lower bound on the auxiliary determinant.

## References

* L. Sernau, `lsernau/grh-lean` at commit `72fead1`, `New/OneLift/LiftVolumeHeight.lean`
  (`New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le`).
-/

public section

namespace RingHom

/-- If `U` preserves the coordinate lattice on `Z` and maps `Z` into `admissible`, while `Λ`
clears the projection of every integral admissible vector, then a lower bound
`exp (-c) ≤ ‖place (det Λ)‖` yields `‖place (det (Z.orthogonalCompression U))‖ ≤ exp c`. -/
theorem norm_det_orthogonalCompression_le {ι 𝕜 E K : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedField K] [IsUltrametricDist K] (place : 𝕜 →+* K) (b : Module.Basis ι 𝕜 E)
    (Z : Submodule 𝕜 E) (U : Module.End 𝕜 E) (Λ : Module.End 𝕜 Z)
    (c : ℝ) (admissible : Set E)
    (hdet : Real.exp (-c) ≤ ‖place (LinearMap.det Λ)‖)
    (hU_lattice : ∀ z : Z, (z : E) ∈ localCoordinateLattice place b →
      U (z : E) ∈ localCoordinateLattice place b)
    (hU_admissible : ∀ z : Z, U (z : E) ∈ admissible)
    (hΛ_projection : ∀ y : E, y ∈ admissible → y ∈ localCoordinateLattice place b →
      ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) ∈ localCoordinateLattice place b) :
    ‖place (LinearMap.det (Z.orthogonalCompression U))‖ ≤ Real.exp c := by
  have hle := norm_det_le_inv_of_comp_preserves_localCoordinateLattice place b Z
    (Z.orthogonalCompression U) Λ (Real.exp_pos (-c)) hdet fun z hz ↦ by
      simpa only [Submodule.orthogonalCompression_apply] using
        hΛ_projection (U (z : E)) (hU_admissible z) (hU_lattice z hz)
  simpa [Real.exp_neg] using hle

end RingHom
