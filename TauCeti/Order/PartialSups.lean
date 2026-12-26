/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PartialSups
import Mathlib.Data.Finset.Card

/-!
# Running maxima of injective maps

The running maximum `partialSups w` of an injective map `w` from a linear order to itself, for
instance of a permutation of `Fin n` or of a sequence of distinct natural numbers, lies above the
identity.

## Main results

* `Function.Injective.le_partialSups_apply`: `i ≤ partialSups w i` for an injective map `w`.

## References

* The argument is that of `EnumerativeCombinatorics.le_prefixMax`, for permutations of `Fin n`, in
  the file `EnumerativeCombinatorics/Permutation/PatternAvoidance.lean` of the Lean library
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa).
-/

public section

open Finset

/-- The running maximum of an injective map from a linear order to itself is at least `i` at
position `i`. -/
theorem Function.Injective.le_partialSups_apply {ι : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] {w : ι → ι} (hw : Function.Injective w) (i : ι) :
    i ≤ partialSups w i := by
  by_contra! h
  exact (card_lt_card (Iic_ssubset_Iic.2 h)).not_ge (card_le_card_of_injOn w
    (fun j hj => by simpa using le_partialSups_of_le w (mem_Iic.1 hj)) hw.injOn)
