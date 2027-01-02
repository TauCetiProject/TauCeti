/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order

/-!
# The Plünnecke–Ruzsa inequality with a bound on the doubling constant

Mathlib states the Plünnecke–Ruzsa inequality with the exact ratio `#(A * B) / #A`, a nonnegative
rational number. Applications usually assume `#(A * B) ≤ K * #A` for some real `K` instead.
`Finset.card_pow_div_pow_le_of_card_mul_le` is the inequality in that form, for `K` in any linearly
ordered field: it gives `#(B ^ m / B ^ n) ≤ K ^ (m + n) * #A`. The additive version is
`Finset.card_nsmul_sub_nsmul_le_of_card_add_le`. Taking `B = A` bounds the iterated difference sets
of a set of small doubling.
-/

public section

open scoped Pointwise

namespace Finset

/-- The **Plünnecke–Ruzsa inequality** with an upper bound `K` for the ratio `#(A * B) / #A`: if `A`
is nonempty and `#(A * B) ≤ K * #A`, then `#(B ^ m / B ^ n) ≤ K ^ (m + n) * #A`. -/
@[to_additive (dont_translate := R) /-- The **Plünnecke–Ruzsa inequality** with an upper bound `K`
for the ratio `#(A + B) / #A`: if `A` is nonempty and `#(A + B) ≤ K * #A`, then
`#(m • B - n • B) ≤ K ^ (m + n) * #A`. -/]
theorem card_pow_div_pow_le_of_card_mul_le {G R : Type*} [CommGroup G] [DecidableEq G] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {A B : Finset G} (hA : A.Nonempty) {K : R}
    (hK : #(A * B) ≤ K * #A) (m n : ℕ) : (#(B ^ m / B ^ n) : R) ≤ K ^ (m + n) * #A := by
  have hA0 : (0 : R) < #A := mod_cast hA.card_pos
  have h : (#(B ^ m / B ^ n) : R) ≤ (#(A * B) / #A) ^ (m + n) * #A := by
    simpa using (NNRat.cast_le (K := R)).2 (pluennecke_ruzsa_inequality_pow_div_pow_mul hA B m n)
  refine h.trans ?_
  gcongr
  rwa [div_le_iff₀ hA0]

end Finset
