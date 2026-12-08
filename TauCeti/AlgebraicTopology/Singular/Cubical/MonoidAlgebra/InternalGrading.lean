/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.DGAlgebra
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# The cubical chain algebra as an internally graded DG algebra

The cohomological grading `TauCeti.cubicalChainGrading` of the cubical chains `C^□_*(G; R)` of a
topological monoid, with `C^□_n` in degree `-n`, is a family of submodules with a decomposition.
Constructions on internally graded algebras, such as the Koszul-signed graded opposite
`TauCeti.GradedOpposite`, take the grading bundled as a `TauCeti.InternalGrading`; this file
records the cubical chains in that form (`TauCeti.cubicalChainInternalGrading`) and the DG algebra
structure for it.

## Main definitions

* `TauCeti.cubicalChainInternalGrading G R`: the cohomological grading of `C^□_*(G; R)` as an
  internal grading.

## Main results

* `TauCeti.cubicalChainInternalGrading_isDGAlgebra`: `C^□_*(G; R)` is a DG algebra for its
  internal grading.
* `TauCeti.cubicalChainLof_mem_cubicalChainInternalGrading`: a chain of dimension `n` lies in
  degree `-n`.
-/

public section

noncomputable section

namespace TauCeti

variable (G : Type*) [Monoid G] [TopologicalSpace G] [ContinuousMul G] (R : Type*) [CommRing R]

-- The module structure is the one of the algebra, as the graded opposite asks. The grading is
-- built with the constructor, so that its pieces reduce to `cubicalChainGrading G R` in every
-- module: DG algebra morphisms for the two presentations then have the same type.
/-- The cohomological grading of the cubical chains `C^□_*(G; R)`, with `C^□_n` in degree `-n`, as
an internal grading: the grading of which `C^□_*(G; R)ᵒᵖ` is the Koszul-signed opposite. -/
abbrev cubicalChainInternalGrading :
    @InternalGrading R (normalizedCubicalChainAlgebra G R) _
      NonUnitalNonAssocSemiring.toAddCommMonoid Algebra.toModule ℤ _ :=
  ⟨cubicalChainGrading G R, DirectSum.Decomposition.isInternal _⟩

/-- `C^□_*(G; R)` is a differential graded algebra for its internal grading. -/
theorem cubicalChainInternalGrading_isDGAlgebra :
    IsDGAlgebra (cubicalChainInternalGrading G R).piece (cubicalChainDifferential G R) :=
  cubicalChain_isDGAlgebra G R

/-- A chain of dimension `n` lies in degree `-n` of the internal grading. -/
theorem cubicalChainLof_mem_cubicalChainInternalGrading {n : ℕ}
    (y : NormalizedCubicalChain G R n) :
    cubicalChainLof G R n y ∈ (cubicalChainInternalGrading G R).piece (-n) :=
  cubicalChainLof_mem G R y

end TauCeti

end
