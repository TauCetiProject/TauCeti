/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# The decomposition group of an infinite place is cyclic

For a Galois extension `K/F` of fields, the decomposition group in `Gal(K/F)` of an infinite place
of `K` is trivial at an unramified place and has order two at a ramified place
(`NumberField.InfinitePlace.not_isUnramified_iff_card_stabilizer_eq_two`). So it is cyclic.

## Main results

* `NumberField.InfinitePlace.isCyclic_stabilizer`: the decomposition group of an infinite place
  is cyclic.
-/

public section

namespace NumberField.InfinitePlace

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- For a Galois extension `K/F` of fields, the decomposition group in `Gal(K/F)` of an infinite
place `w` of `K` is cyclic: it has order one or two. -/
theorem isCyclic_stabilizer (w : InfinitePlace K) :
    IsCyclic (MulAction.stabilizer (K ≃ₐ[F] K) w) := by
  by_cases h : w.IsUnramified F
  · have : Subsingleton (MulAction.stabilizer (K ≃ₐ[F] K) w) := by
      rw [h.stabilizer_eq_bot]
      infer_instance
    infer_instance
  · exact isCyclic_of_prime_card (not_isUnramified_iff_card_stabilizer_eq_two.mp h)

end NumberField.InfinitePlace
