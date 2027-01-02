/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.QuotientCovering

/-!
# The Kronecker pairing on Milnor's classifying space

The comparisons with group homology and cohomology preserve the Kronecker pairing in every
degree for trivial coefficients. This follows by applying the pairing identity for quotient
covers to the projection from the contractible space `universalGSpace G` to `classifyingSpace G`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

-- Specify the linear map codomain so simp indexes the pairing at N, as it does after
-- reducing the carrier of ModuleCat.of k N.
/-- The canonical comparisons on Milnor's classifying space identify the group cohomology
pairing with the singular Kronecker pairing. -/
@[simp]
theorem cohomologyEvaluation_classifyingSpaceSingularCohomologyIsoGroupCohomology
    (k : Type u) [CommRing k] (G : Type u) [Group G] (N : Type u) [AddCommGroup N]
    [Module k N] (n : ℕ)
    (β : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k N) n)
    (z : ((singularChains k).obj (TopCat.of (classifyingSpace G))).homology n) :
    DFunLike.coe (F := _ →ₗ[k] N)
        (groupCohomology.cohomologyEvaluation k G N n
          ((classifyingSpaceSingularCohomologyIsoGroupCohomology k G N n).hom β)).hom
        ((classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom z) =
      (TopCat.of (classifyingSpace G)).singularKronecker k n β z := by
  rw [classifyingSpaceSingularCohomologyIsoGroupCohomology_def,
    classifyingSpaceSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology,
    IsQuotientCoveringMap.cohomologyEvaluation_singularCohomologyIsoGroupCohomology]

end TauCeti
