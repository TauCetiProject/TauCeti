/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Algebra.Module.Lattice.ValuationRing
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.Normed.Ring.IntegralScalars
import TauCeti.Analysis.Normed.Module.Bases.FullLattice

/-!
# Orthogonal projections of full lattices over a valuation ring

Let `R` be a valuation ring with fraction field `𝕜 = ℝ` or `ℂ`, for instance the integral scalars
`place.integralScalarSubring` of a place of `𝕜` with values in an ultrametric normed field. For a
full lattice `L` of an inner product space `E` over `R` and subspaces `Z ≤ A` of `E`, the
orthogonal projection to `Z` of the part `L ∩ A` of `L` lying in `A` is a full lattice of `Z`.
It contains `L ∩ Z` (`Submodule.comap_subtype_le_map_inf_of_le` with
`orthogonalProjectionOnto_mem_subspace_eq_self`). When an auxiliary operator `Λ` on `Z` clears the
orthogonal projection of `U z` into `L` for every `z ∈ Z ∩ L`, the lower bound
`exp (-c) ≤ ‖place (det Λ)‖` bounds the compression determinant `‖place (det (pr_Z U |_Z))‖` by
`exp c`.

## Main results

* `Submodule.isFullLattice_map_orthogonalProjectionOnto_inf`: for subspaces `Z ≤ A` of an inner
  product space and a full lattice `L` over a valuation ring with fraction field `𝕜`, the
  orthogonal projection of `L ∩ A` to `Z` is a full lattice of `Z`.
* `RingHom.norm_det_orthogonalCompression_le_of_isFullLattice`: if applying `Λ` after compressing
  `U` to `Z` preserves a full `place.integralScalarSubring`-lattice `L` on `Z`, then
  `exp (-c) ≤ ‖place (det Λ)‖` gives `‖place (det (Z.orthogonalCompression U))‖ ≤ exp c`.

## Attribution

`RingHom.norm_det_orthogonalCompression_le_of_isFullLattice` generalizes the former
coordinate-lattice theorem `RingHom.norm_det_orthogonalCompression_le` and is adapted from
`New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from `lsernau/grh-lean`, commit `72fead1`,
Copyright 2026 Anthropic, PBC).
-/

public section

namespace Submodule

/-- Let `R` be a valuation ring with fraction field `𝕜 = ℝ` or `ℂ`, `L` a full lattice of an inner
product space `E` over `R`, and `Z ≤ A` subspaces of `E` with `Z` admitting an orthogonal
projection. Then the orthogonal projection of `L ∩ A` to `Z` is a full lattice of `Z`. -/
theorem isFullLattice_map_orthogonalProjectionOnto_inf {R 𝕜 E : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] [RCLike 𝕜] [Algebra R 𝕜] [IsFractionRing R 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Module R E] [IsScalarTower R 𝕜 E] (L : Submodule R E)
    [L.IsFullLattice 𝕜] {Z A : Submodule 𝕜 E} [Z.HasOrthogonalProjection] (hZA : Z ≤ A) :
    ((L ⊓ A.restrictScalars R).map
      ((Z.orthogonalProjectionOnto : E →ₗ[𝕜] Z).restrictScalars R)).IsFullLattice 𝕜 :=
  isFullLattice_map_inf_of_valuationRing L _ <| eq_top_iff.2 fun z _ ↦
    ⟨z, hZA z.property, orthogonalProjectionOnto_mem_subspace_eq_self z⟩

end Submodule

namespace RingHom

/-- If applying `Λ` after compressing `U` to `Z` preserves a full `place.integralScalarSubring`-
lattice `L` on `Z`, then the lower bound `exp (-c) ≤ ‖place (det Λ)‖` gives the upper bound
`exp c` for the determinant norm of the orthogonal compression `Z.orthogonalCompression U`. -/
theorem norm_det_orthogonalCompression_le_of_isFullLattice {𝕜 E K : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedField K] [IsUltrametricDist K] (place : 𝕜 →+* K)
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice 𝕜]
    (Z : Submodule 𝕜 E) [Z.HasOrthogonalProjection] (U : Module.End 𝕜 E) (Λ : Module.End 𝕜 Z)
    (c : ℝ) (hdet : Real.exp (-c) ≤ ‖place (LinearMap.det Λ)‖)
    (hΛ_projection : ∀ z : Z, (z : E) ∈ L →
      ((Λ (Z.orthogonalProjectionOnto (U z)) : Z) : E) ∈ L) :
    ‖place (LinearMap.det (Z.orthogonalCompression U))‖ ≤ Real.exp c := by
  have hle := place.norm_det_le_inv_of_comp_preserves_fullLattice L Z
    (Z.orthogonalCompression U) Λ (Real.exp_pos (-c)) hdet fun z hz ↦ by
      simpa only [Submodule.orthogonalCompression_apply] using hΛ_projection z hz
  simpa [Real.exp_neg] using hle

end RingHom
