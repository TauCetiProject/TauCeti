/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.Algebra.CharZero.OrderOfNegOne
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# The unit index `u` of an imaginary quadratic field

Heights of Heegner points and the Gross–Zagier formula carry a factor `u²`, where `u` is the
order of `𝓞_K^× / {±1}` for an imaginary quadratic field `K`: the number of units up to sign,
which is also the order of the effective stabilizer of a CM point. This is half the number
`w = torsionOrder K` of roots of unity in `K`, not `w` itself.

We define `halfTorsionOrder K := torsionOrder K / 2` in `ℚ` for every field `K`.
It is the index of `{±1}` in the roots of unity. For an imaginary quadratic field every unit is a
root of unity, so it is the index of `{±1}` in the units. From the count of roots of unity it is
`3` at discriminant `-3`, `2` at discriminant `-4`, and `1` otherwise.

## Main definitions and results

* `TauCeti.NumberField.Units.halfTorsionOrder`: half the number of roots of unity, in `ℚ`.
* `TauCeti.NumberField.Units.two_mul_halfTorsionOrder`: `2 * u = w`.
* `TauCeti.NumberField.Units.halfTorsionOrder_pos`: `0 < u` in a number field, so the `u²`
  denominators of height identities are nonzero.
* `TauCeti.NumberField.Units.halfTorsionOrder_ne_torsionOrder`: `u ≠ w`.
* `TauCeti.NumberField.Units.halfTorsionOrder_eq_relIndex_zpowers_neg_one`: `u` is the index of
  `{±1}` in the roots of unity.
* `TauCeti.NumberField.Units.halfTorsionOrder_eq_index_zpowers_neg_one`: for unit rank zero (an
  imaginary quadratic field, or `ℚ`), `u` is the index of `{±1}` in the units.
* `TauCeti.NumberField.Units.halfTorsionOrder_eq_of_finrank_eq_two`: for a quadratic field of
  discriminant `D`, `u` is `2` if `D = -4`, `3` if `D = -3`, and `1` otherwise.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
  Chapter I, §6.
* L. Cai, J. Shu and Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, §1.
-/

public section

open NumberField NumberField.Units Module
open scoped NumberField

namespace TauCeti.NumberField.Units

variable (K : Type*) [Field K]

/-- Half the number of roots of unity of a field `K`, as a rational number (meaningful mainly for
number fields). For an
imaginary quadratic field this is the unit index `u = #(𝓞_K^× / {±1})` of the Gross–Zagier
formula (`halfTorsionOrder_eq_index_zpowers_neg_one`). For a real quadratic field the unit group
is infinite and this is not that index. -/
noncomputable def halfTorsionOrder : ℚ :=
  (torsionOrder K : ℚ) / 2

theorem halfTorsionOrder_def : halfTorsionOrder K = (torsionOrder K : ℚ) / 2 := by
  rw [halfTorsionOrder]

/-- `2u = w`. -/
theorem two_mul_halfTorsionOrder : 2 * halfTorsionOrder K = torsionOrder K := by
  rw [halfTorsionOrder]
  ring

/-- Half the number of roots of unity of a number field is positive: `w ≥ 1`, so `w / 2 > 0`. -/
theorem halfTorsionOrder_pos [NumberField K] : 0 < halfTorsionOrder K := by
  rw [halfTorsionOrder]
  exact div_pos (Nat.cast_pos.mpr (torsionOrder_pos K)) two_pos

/-- Half the number of roots of unity of a number field is nonzero. -/
@[simp]
theorem halfTorsionOrder_ne_zero [NumberField K] : halfTorsionOrder K ≠ 0 :=
  (halfTorsionOrder_pos K).ne'

/-- Half the number of roots of unity of a number field differs from `w`: `0 < w / 2`, so
`w / 2 ≠ w`. -/
theorem halfTorsionOrder_ne_torsionOrder [NumberField K] :
    halfTorsionOrder K ≠ torsionOrder K := by
  rw [← two_mul_halfTorsionOrder]
  linarith [halfTorsionOrder_pos K]

variable {K} [NumberField K]

/-- **Half the number of roots of unity of a quadratic field from its discriminant.** For a
quadratic field of discriminant `D` it is `2` if `D = -4`, `3` if `D = -3`, and `1` otherwise.
For an imaginary quadratic field this is the unit index `u`. -/
theorem halfTorsionOrder_eq_of_finrank_eq_two (hK : finrank ℚ K = 2) :
    halfTorsionOrder K = if discr K = -4 then 2 else if discr K = -3 then 3 else 1 := by
  rw [halfTorsionOrder, torsionOrder_eq_of_finrank_eq_two hK]
  split_ifs <;> norm_num

/-- **Half the number of roots of unity is the index of `{±1}` among them.** In any number
field, `u = w / 2` is the index of the subgroup `{±1}` in the torsion subgroup of `𝓞_K^×`. -/
theorem halfTorsionOrder_eq_relIndex_zpowers_neg_one :
    halfTorsionOrder K = (Subgroup.zpowers (-1 : (𝓞 K)ˣ)).relIndex (torsion K) := by
  have hle : Subgroup.zpowers (-1 : (𝓞 K)ˣ) ≤ torsion K :=
    Subgroup.zpowers_le.mpr neg_one_mem_torsion
  have h := Subgroup.relIndex_mul_card (Subgroup.zpowers (-1 : (𝓞 K)ˣ)) (torsion K)
  rw [inf_of_le_left hle, Nat.card_zpowers, TauCeti.Units.orderOf_neg_one_of_charZero] at h
  rw [halfTorsionOrder, torsionOrder, ← h]
  push_cast
  ring

/-- **The unit index is the index of `{±1}`.** If the unit rank is zero, as for `ℚ` and for an
imaginary quadratic field, every unit is a root of unity, so `u = w / 2` is the index of the
subgroup `{±1}` in `𝓞_K^×`. -/
theorem halfTorsionOrder_eq_index_zpowers_neg_one (hr : rank K = 0) :
    halfTorsionOrder K = (Subgroup.zpowers (-1 : (𝓞 K)ˣ)).index := by
  rw [halfTorsionOrder_eq_relIndex_zpowers_neg_one, torsion_eq_top_of_rank_eq_zero hr,
    Subgroup.relIndex_top_right]

end TauCeti.NumberField.Units
