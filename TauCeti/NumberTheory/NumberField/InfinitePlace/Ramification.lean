/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# The decomposition group of an infinite place is cyclic

For an extension `K/F` of fields, the decomposition group in `K ≃ₐ[F] K` of an infinite place of
`K` has order one or two (`NumberField.InfinitePlace.nat_card_stabilizer_eq_one_or_two`). So it is
cyclic.

## Main results

* `NumberField.InfinitePlace.isCyclic_stabilizer`: the decomposition group of an infinite place
  is cyclic.
-/

public section

namespace NumberField.InfinitePlace

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]

/-- For an extension `K/F` of fields, the decomposition group in `K ≃ₐ[F] K` of an infinite place
`w` of `K` is cyclic: it has order one or two. -/
theorem isCyclic_stabilizer (w : InfinitePlace K) :
    IsCyclic (MulAction.stabilizer (K ≃ₐ[F] K) w) :=
  isCyclic_of_card_dvd_prime (p := 2)
    ((nat_card_stabilizer_eq_one_or_two F w).elim (fun h ↦ h.dvd.trans (one_dvd 2)) Eq.dvd)

end NumberField.InfinitePlace
