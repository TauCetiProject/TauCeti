/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Algebra.Module.Lattice.ValuationRing

/-!
# Orthogonal projections of full lattices over a valuation ring

Let `R` be a valuation ring with fraction field `𝕜 = ℝ` or `ℂ`, for instance the integral scalars
`place.integralScalarSubring` of a place of `𝕜` with values in an ultrametric normed field. For a
full lattice `L` of an inner product space `E` over `R` and subspaces `Z ≤ A` of `E`, the
orthogonal projection to `Z` of the part `L ∩ A` of `L` lying in `A` is a full lattice of `Z`.
It contains `L ∩ Z` (`Submodule.comap_subtype_le_map_inf_of_le` with
`orthogonalProjectionOnto_mem_subspace_eq_self`).

## Main results

* `Submodule.isFullLattice_map_orthogonalProjectionOnto_inf`: for subspaces `Z ≤ A` of an inner
  product space and a full lattice `L` over a valuation ring with fraction field `𝕜`, the
  orthogonal projection of `L ∩ A` to `Z` is a full lattice of `Z`.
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
