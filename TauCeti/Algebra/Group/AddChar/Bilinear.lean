/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Bicharacters from integer-valued biadditive maps

An integer-valued biadditive map `B` on an additive monoid `A` and a unit `t` of a commutative
monoid `M` give the bicharacter `(a, b) ↦ t^B(a, b)` on `A`. It is symmetric when `B` is, and when
`t` has infinite order, `t^B(a, ·)` is trivial exactly when `B(a, ·)` vanishes.

## Main definitions

* `AddChar.zpowBichar B t`: the bicharacter `(a, b) ↦ t^B(a, b)`.
-/

public section

namespace AddChar

variable {A M : Type*} [AddCommMonoid A] [CommMonoid M]

/-- The bicharacter `(a, b) ↦ t^B(a, b)` of an integer-valued biadditive map `B` and a unit
`t`. -/
def zpowBichar (B : A →+ A →+ ℤ) (t : Mˣ) : AddChar A (AddChar A M) where
  toFun a :=
    { toFun := fun b => ↑(t ^ B a b)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun b b' => by simp [zpow_add] }
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' a a' := by ext; simp [zpow_add]

variable (B : A →+ A →+ ℤ) (t : Mˣ)

/-- The bicharacter of `B` and `t` is `t` raised to `B`. -/
@[simp]
theorem zpowBichar_apply (a b : A) : zpowBichar B t a b = ↑(t ^ B a b) :=
  (rfl)

/-- The bicharacter of a symmetric map is symmetric. -/
theorem zpowBichar_comm {B : A →+ A →+ ℤ} (hB : ∀ a b, B a b = B b a) (a b : A) :
    zpowBichar B t a b = zpowBichar B t b a := by
  rw [zpowBichar_apply, zpowBichar_apply, hB]

/-- For `t` of infinite order, `t^B(a, ·)` is trivial exactly when `B(a, ·)` vanishes. -/
theorem forall_zpowBichar_eq_one_iff {t : Mˣ} (ht : ¬IsOfFinOrder t) (a : A) :
    (∀ b, zpowBichar B t a b = 1) ↔ B a = 0 := by
  have hinj := injective_zpow_iff_not_isOfFinOrder.mpr ht
  simp only [zpowBichar_apply, Units.val_eq_one, AddMonoidHom.ext_iff, AddMonoidHom.zero_apply]
  exact forall_congr' fun b => ⟨fun h => hinj (h.trans (zpow_zero t).symm),
    fun h => by rw [h, zpow_zero]⟩

end AddChar
