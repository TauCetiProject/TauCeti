/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Cartan
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units

/-!
# Orders of Cartan subgroups over `𝔽₅` and `𝔽₂`

Over `𝔽_p` the three kinds of quadratic algebra give Cartan subgroups of three different orders:
the split algebra `𝔽_p × 𝔽_p` gives `(p - 1)²`, the ramified algebra `𝔽_p[x]/(x²)` gives
`p(p - 1)`, and the field `𝔽_{p²}` gives `p² - 1`. At `p = 5` these are `16 < 20 < 24`, and at
`p = 2` the ramified and non-split orders are `2 < 3`. Over `𝔽₂` the split algebra
`𝔽₂[ω]/(ω² - ω)` has `b = 1 ≠ 0`, so its Cartan subgroup has index two in the extended Cartan
subgroup, while for the ramified algebra `𝔽₂[ω]/(ω²)` the two coincide.
-/

public section

open QuadraticAlgebra

namespace TauCeti.QuadraticAlgebraCartanExamples

/-- Five is prime, so its residue ring is a field. -/
local instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Two is prime, so its residue ring is a field. -/
local instance instPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- `(ℤ/5)ˣ` has four elements. -/
private theorem natCard_units_zmod_five : Nat.card (ZMod 5)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

/-- `(ℤ/2)ˣ` is trivial. -/
private theorem natCard_units_zmod_two : Nat.card (ZMod 2)ˣ = 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

/-- Two is nonzero modulo five. -/
local instance instNeZeroTwoModFive : NeZero (2 : ZMod 5) := ⟨by decide⟩

/-- `ω² = 1` over `𝔽₅` has discriminant `4 = 2²`, so it splits: the split Cartan subgroup has
order `16`. -/
example : Nat.card (cartan (1 : ZMod 5) 0) = 16 := by
  refine (card_cartan_of_algEquiv_prod
    (algEquivProdOfDiscrSq (s := 2) (by rw [discr_def]; decide) (by decide))).trans ?_
  rw [natCard_units_zmod_five]
  norm_num

/-- `ω² = 0` over `𝔽₅`: the ramified Cartan subgroup has order `20`. -/
example : Nat.card (cartan (0 : ZMod 5) 0) = 20 := by
  rw [card_cartan_of_double_root 0 (by simp) (by simp), natCard_units_zmod_five, Nat.card_zmod]

/-- `2` is not a square modulo `5`, so `ω² = 2` gives the non-split Cartan subgroup, of
order `24`. -/
example : Nat.card (cartan (2 : ZMod 5) 0) = 24 := by
  have : Fact (∀ r : ZMod 5, r ^ 2 ≠ 2 + 0 * r) := ⟨by decide⟩
  exact card_cartan_of_no_root.trans (by norm_num [Nat.card_zmod])

/-- `ω² = 0` over `𝔽₂`: the ramified Cartan subgroup `{1, 1 + ω}` has order `2`. -/
example : Nat.card (cartan (0 : ZMod 2) 0) = 2 := by
  rw [card_cartan_of_double_root 0 (by simp) (by simp), natCard_units_zmod_two, Nat.card_zmod]

/-- `ω² = ω + 1` has no root in `𝔽₂`: the non-split Cartan subgroup has order `3`. -/
example : Nat.card (cartan (1 : ZMod 2) 1) = 3 := by
  have : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩
  exact card_cartan_of_no_root.trans (by norm_num [Nat.card_zmod])

/-- Over `𝔽₂` the split algebra has `b = 1`, so its canonical involution is not the identity and
the split Cartan subgroup has index two in its extended Cartan subgroup. -/
example : (cartan (0 : ZMod 2) 1).relIndex (extendedCartan 0 1) = 2 :=
  relIndex_cartan_extendedCartan (by decide)

/-- The ramified algebra `𝔽₂[ω]/(ω²)` has `2 = 0` and `b = 0`, so its canonical involution is the
identity and the extended Cartan subgroup is the Cartan subgroup itself. -/
example : extendedCartan (0 : ZMod 2) 0 = cartan 0 0 :=
  extendedCartan_eq_cartan_iff.mpr ⟨by decide, rfl⟩

end TauCeti.QuadraticAlgebraCartanExamples
