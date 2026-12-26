/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# Commuting maps applied to alternating arrays

The two orders of applying a pair of homomorphisms agree. The contributions
of the two orders of an off-diagonal pair therefore cancel. In the additive
form this gives the vanishing double divergence of an alternating tensor,
including for coefficients with 2-torsion.
-/

public section

namespace Finset

/-- The iterated product of commuting homomorphisms applied to the transposed
entries of a multiplicatively alternating array is one. -/
@[to_additive /-- The iterated sum of commuting additive maps applied to the transposed
entries of an alternating array is zero. The diagonal condition matters in characteristic two. -/]
theorem prod_map_prod_map_eq_one_of_alternating {ι M F : Type*} [CommMonoid M]
    [FunLike F M M] [MonoidHomClass F M M] (s : Finset ι) (d : ι → F)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Function.Commute (d i) (d j))
    {U : ι → ι → M} (hU : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → U i j * U j i = 1)
    (hdiag : ∀ i ∈ s, U i i = 1) :
    ∏ i ∈ s, d i (∏ j ∈ s, d j (U j i)) = 1 := by
  simp only [map_prod]
  refine prod_prod_eq_one_of_diag s (fun i hi ↦ by simp [hdiag i hi]) ?_
  intro i hi j hj hij
  rw [hc i hi j hj hij (U j i), ← map_mul, ← map_mul, hU j hj i hi hij.symm, map_one, map_one]

end Finset
