/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.Topology.CWComplex.Classical.Regular.Basic

/-!
# Simplicial realizations are regular CW complexes

The CW structure `AbstractSimplicialComplex.realizationCWComplex K` on the realization of an
abstract simplicial complex `K` is regular: the characteristic map of a face parametrizes its closed
simplex injectively. This is the basic source of regular CW complexes. No finiteness of `K` is
needed.
-/

public section

open Set Topology

namespace AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι]

/-- **The CW structure on the realization of a simplicial complex is regular.** -/
theorem isRegular_realizationCWComplex (K : AbstractSimplicialComplex ι) :
    letI := realizationCWComplex K
    RelCWComplex.IsRegular (univ : Set (Realization K)) := by
  let := realizationCWComplex K
  refine RelCWComplex.isRegular_iff.2 fun n i ↦ ?_
  obtain ⟨c, rfl⟩ := (realizationCellEquiv K n).symm.surjective i
  rw [map_realizationCellEquiv_symm]
  exact c.injOn_characteristicMap_closedBall

end AbstractSimplicialComplex
