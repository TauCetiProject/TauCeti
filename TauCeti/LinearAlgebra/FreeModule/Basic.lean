/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# A basis of a finite free module indexed by `Fin n`

Mathlib's `Module.Free.chooseBasis` is a basis of a free module indexed by a chosen type, and
`Module.finBasis` is a basis of a finite free module indexed by `Fin (Module.finrank R M)`, over a
ring with the strong rank condition. This file reindexes `Module.Free.chooseBasis` by `Fin n`, with
`n` the number of elements of the chosen index type. No condition on the ring is needed, so it also
applies to modules over the zero ring.

## Main definitions

* `Module.Free.chooseFinBasis`: a basis of a finite free module indexed by `Fin n`.
-/

public section

namespace Module.Free

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- A basis of a finite free module `M` indexed by `Fin n`, where `n` is the number of elements of
`Module.Free.ChooseBasisIndex R M`. Unlike `Module.finBasis`, it does not need the strong rank
condition, so `R` may be the zero ring. -/
noncomputable def chooseFinBasis : Basis (Fin (Fintype.card (ChooseBasisIndex R M))) R M :=
  (chooseBasis R M).reindex (Fintype.equivFin _)

/-- The basis `Module.Free.chooseFinBasis` is `Module.Free.chooseBasis`, reindexed. -/
theorem chooseFinBasis_def :
    chooseFinBasis R M = (chooseBasis R M).reindex (Fintype.equivFin _) :=
  (rfl)

end Module.Free
