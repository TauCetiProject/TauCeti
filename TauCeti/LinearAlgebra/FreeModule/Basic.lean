/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Free modules: a basis indexed by `Fin n`, and multiplication by a non-unit

Mathlib's `Module.Free.chooseBasis` is a basis of a free module indexed by a chosen type, and
`Module.finBasis` is a basis of a finite free module indexed by `Fin (Module.finrank R M)`, over a
ring with the strong rank condition. This file reindexes `Module.Free.chooseBasis` by `Fin n`, with
`n` the number of elements of the chosen index type. No condition on the ring is needed, so it also
applies to modules over the zero ring.

It also shows that multiplication by a non-unit is not surjective on a nontrivial free module. For
instance, a nontrivial free abelian group is not `2`-divisible.

## Main definitions

* `Module.Free.chooseFinBasis`: a basis of a finite free module indexed by `Fin n`.

## Main results

* `Module.Free.exists_forall_smul_ne`: some element of a nontrivial free module is not a multiple of
  a given non-unit.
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

/-- If `r` is not a unit, some element of a nontrivial free module is not a multiple of `r`. -/
theorem exists_forall_smul_ne {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module.Free R M] [Nontrivial M] {r : R} (hr : ¬ IsUnit r) : ∃ x : M, ∀ m : M, r • m ≠ x := by
  obtain ⟨i⟩ := (chooseBasis R M).index_nonempty
  refine ⟨chooseBasis R M i, fun m h ↦ hr <| .of_mul_eq_one ((chooseBasis R M).repr m i) ?_⟩
  rw [← smul_eq_mul, ← smul_apply, ← map_smul, h, Basis.repr_self, Finsupp.single_eq_same]

end Module.Free
