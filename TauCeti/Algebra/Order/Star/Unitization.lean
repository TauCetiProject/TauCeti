/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Unitization

/-!
# The star order on a unitization

Mathlib orders the unitization `Unitization R A` of a star-ordered nonunital ring `A` over a
star-ordered commutative ring `R` with a proper star by the sums of elements `s⋆ s`, and shows that
the scalar part of a nonnegative element is nonnegative (`Unitization.of_mem_starOrder`). So an
element `t` with `t⋆ t ≤ a` for some `a` of `A` has `(t.fst)⋆ t.fst ≤ 0`, and its scalar part
vanishes (`Unitization.fst_eq_zero_of_star_mul_self_le`).
-/

public section

namespace Unitization

variable {R A : Type*} [CommRing R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
  [IsProperStar R] [NonUnitalRing A] [StarRing A] [PartialOrder A] [StarOrderedRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]

/-- An element `t` of the unitization with `t⋆ t ≤ a` for some `a` of `A` has scalar part `0`. -/
theorem fst_eq_zero_of_star_mul_self_le {t : Unitization R A} {a : A}
    (h : star t * t ≤ (a : Unitization R A)) : t.fst = 0 := by
  have := (of_mem_starOrder (StarOrderedRing.nonneg_iff.mp (sub_nonneg.mpr h))).1
  simp only [toProd_sub, Prod.fst_sub, fst_inr, fst_mul, fst_star, zero_sub,
    Left.nonneg_neg_iff] at this
  exact star_mul_self_eq_zero.mp (le_antisymm this (star_mul_self_nonneg _))

end Unitization
