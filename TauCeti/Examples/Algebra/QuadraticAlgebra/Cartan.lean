/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Cartan
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Orders of Cartan subgroups over small residue fields

Over `𝔽₅`, the split algebra `ω² = ω`, the ramified algebra `ω² = 0` and the field `ω² = 2` give
Cartan subgroups of orders `16`, `20` and `24`, strictly increasing: `(p - 1)² < p(p - 1) < p² - 1`.
Over `𝔽₂` the same three algebras (with `ω² = 1 + ω` for the field) give orders `1`, `2` and `3`.
In characteristic two the involution `!![1, b; 0, -1]` is still not the identity when `b = 1`:
the extended split Cartan subgroup over `𝔽₂` has order `2` although the Cartan subgroup is
trivial, and the extended Cartan subgroup of the field `𝔽₄` over `𝔽₂` is all of `GL₂(𝔽₂)`.
-/

public noncomputable section

open QuadraticAlgebra

namespace TauCeti.QuadraticAlgebraCartanExamples

/-- The order of a Cartan subgroup over a prime field counts the pairs of nonzero norm. -/
private theorem natCard_cartan_eq_card {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Nat.card (cartan a b) =
      Nat.card {q : ZMod p × ZMod p // q.1 ^ 2 + b * q.1 * q.2 - a * q.2 ^ 2 ≠ 0} := by
  rw [natCard_cartan, ← card_periodMatrixGroup, card_periodMatrixGroup_eq_card_norm_units]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isUnit_iff_ne_zero)

local instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

example : Nat.card (cartan (0 : ZMod 5) 1) = 16 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (0 : ZMod 5) 0) = 20 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (2 : ZMod 5) 0) = 24 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (0 : ZMod 2) 1) = 1 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (0 : ZMod 2) 0) = 2 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

example : Nat.card (cartan (1 : ZMod 2) 1) = 3 := by
  rw [natCard_cartan_eq_card, Nat.card_eq_fintype_card]; decide

/-- The extended split Cartan subgroup over `𝔽₂` has order `2`, although the Cartan subgroup is
trivial. -/
example : Nat.card (extendedCartan (0 : ZMod 2) 1) = 2 := by
  have h : ¬((2 : ZMod 2) = 0 ∧ (1 : ZMod 2) = 0) := by decide
  rw [natCard_extendedCartan h, ← natCard_cartan, natCard_cartan_eq_card, Nat.card_eq_fintype_card]
  decide

/-- The extended non-split Cartan subgroup over `𝔽₂` is all of `GL₂(𝔽₂)`. -/
example : extendedCartan (1 : ZMod 2) 1 = ⊤ := by
  have h : ¬((2 : ZMod 2) = 0 ∧ (1 : ZMod 2) = 0) := by decide
  have hGL : Nat.card (GL (Fin 2) (ZMod 2)) = 6 :=
    (Matrix.card_GL_field (𝔽 := ZMod 2) 2).trans (by simp [Fin.prod_univ_two])
  apply Subgroup.eq_top_of_card_eq
  rw [natCard_extendedCartan h, ← natCard_cartan, natCard_cartan_eq_card, Nat.card_eq_fintype_card,
    hGL]
  decide

end TauCeti.QuadraticAlgebraCartanExamples
