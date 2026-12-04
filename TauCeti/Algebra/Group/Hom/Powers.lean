/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Set.Finite.Basic
import TauCeti.Algebra.Ring.Powers

/-!
# Powers of a character with infinite range

The natural powers `χ ^ n` of a monoid homomorphism `χ : G →* K` into a commutative semiring with
cancellation away from zero (`IsCancelMulZero`) are pairwise distinct whenever `χ` has infinite
range. This supplies families of distinct characters for Dedekind independence.
-/

public section

namespace MonoidHom

/-- The natural powers of a monoid homomorphism into a commutative semiring with cancellation away
from zero are pairwise distinct if its range is infinite. -/
theorem injective_pow_of_infinite_range {G K : Type*} [MulOneClass G] [CommSemiring K]
    [IsCancelMulZero K] (χ : G →* K) (h : (Set.range χ).Infinite) :
    Function.Injective fun n : ℕ => χ ^ n := by
  intro m n hmn
  by_contra hne
  exact h ((TauCeti.finite_setOf_pow_eq_pow hne).subset <| Set.range_subset_iff.mpr fun g => by
    have hge := DFunLike.congr_fun hmn g
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply] at hge
    exact hge)

end MonoidHom
