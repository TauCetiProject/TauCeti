/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Bases of free modules indexed by linearly ordered types

Constructions such as ordered monomials (for instance the PBW monomials of an enveloping algebra)
need a basis indexed by a linearly ordered type. Every free module has one: the index type of
`Module.Free.chooseBasis` carries the linear order `IsWellOrder.linearOrder WellOrderingRel`.

## Main statements

* `Module.Free.exists_linearOrder_basis`: a free module has a basis indexed by a linearly ordered
  type in the same universe.
-/

public section

namespace Module.Free

universe u v

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M] [Module.Free R M]

/-- A free module has a basis indexed by a linearly ordered type in its own universe, namely
`Module.Free.chooseBasis` with its index type well-ordered by `WellOrderingRel`. -/
theorem exists_linearOrder_basis : ∃ (ι : Type v) (_ : LinearOrder ι), Nonempty (Basis ι R M) :=
  ⟨_, IsWellOrder.linearOrder WellOrderingRel, ⟨chooseBasis R M⟩⟩

end Module.Free
