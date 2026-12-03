/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.CharZero.OrderOfNegOne

/-!
# Torsion units of a number field

The torsion subgroup of the units of a number field `K` is cyclic, so `K` contains a primitive
root of unity of order `torsionOrder K`. That root generates a cyclotomic subfield of degree
`φ(torsionOrder K)`, which bounds the totient of the torsion order by the degree of `K`. When the
unit rank is zero, Dirichlet's unit theorem leaves only the torsion: every unit is a root of
unity. These are the inputs to the count of roots of unity in a quadratic field.

A number field with a real infinite place has no roots of unity other than `±1`: a primitive root
of unity of order greater than `2` has no real embedding
(`IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt`). So the torsion subgroup of the
units is `{1, -1}` and the torsion order is `2`. This generalises Mathlib's
`NumberField.Units.torsionOrder_eq_two_of_odd_finrank`, which obtains the real place from odd
degree, to every field with a real place, in particular to the real quadratic fields.

Heights of Heegner points and the Gross–Zagier formula carry a factor `u²`, where for an imaginary
quadratic field `u` is the order of `𝓞_K^× / {±1}`. This is half the number `w = torsionOrder K` of
roots of unity, `halfTorsionOrder K := torsionOrder K / 2` in `ℚ`, defined for every field. In any
number field it is the index of `{±1}` in the roots of unity, and when the unit rank is zero, as
for an imaginary quadratic field, it is the index of `{±1}` in the units.

## Main results

* `TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder`: `K` contains a primitive
  root of unity of order `torsionOrder K`.
* `TauCeti.NumberField.Units.totient_torsionOrder_le_finrank`: `φ(torsionOrder K) ≤ [K : ℚ]`.
* `TauCeti.NumberField.Units.torsion_eq_top_of_rank_eq_zero`: with unit rank zero, every unit
  is torsion.
* `TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal`: with a real place, every
  torsion unit is `1` or `-1`.
* `TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal`: with a real place, the torsion
  order is `2`.
* `TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two`: with torsion
  order `2`, every torsion unit is `1` or `-1`.
* `TauCeti.NumberField.Units.halfTorsionOrder`: half the number of roots of unity, in `ℚ`, with
  `2 * u = w` (`two_mul_halfTorsionOrder`), `0 < u` in a number field (`halfTorsionOrder_pos`)
  and `u ≠ w` (`halfTorsionOrder_ne_torsionOrder`).
* `TauCeti.NumberField.Units.halfTorsionOrder_eq_relIndex_zpowers_neg_one`: `u` is the index of
  `{±1}` in the roots of unity.
* `TauCeti.NumberField.Units.halfTorsionOrder_eq_index_zpowers_neg_one`: for unit rank zero (an
  imaginary quadratic field, or `ℚ`), `u` is the index of `{±1}` in the units.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
  Chapter I, §6.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

namespace TauCeti.NumberField.Units

variable {K : Type*} [Field K] [NumberField K]

/-- A number field contains a primitive root of unity whose order is the torsion order: a
generator of the cyclic torsion subgroup of the units. The argument is extracted from the proof
of Mathlib's `IsCyclotomicExtension.Rat.torsionOrder_eq`. -/
theorem exists_isPrimitiveRoot_torsionOrder : ∃ ζ : K, IsPrimitiveRoot ζ (torsionOrder K) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  exact ⟨_, hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)⟩

/-- The totient of the torsion order is at most the degree: a primitive root of unity of order
`torsionOrder K` generates a subfield of degree `φ(torsionOrder K)`. -/
theorem totient_torsionOrder_le_finrank : (torsionOrder K).totient ≤ Module.finrank ℚ K := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_torsionOrder (K := K)
  simpa using hζ.lcm_totient_le_finrank hζ
    (Polynomial.cyclotomic.irreducible_rat (by simp [torsionOrder_pos]))

/-- **With unit rank zero, every unit is a root of unity.** Dirichlet's unit theorem writes a
unit as a torsion unit times a product over an empty fundamental system. -/
theorem torsion_eq_top_of_rank_eq_zero (h : rank K = 0) : torsion K = ⊤ := by
  have : IsEmpty (Fin (rank K)) := by
    rw [h]
    infer_instance
  simpa [Set.range_eq_empty] using closure_fundSystem_sup_torsion_eq_top K

/-- In a number field with a real infinite place, every torsion unit is `1` or `-1`. -/
theorem torsion_eq_one_or_neg_one_of_isReal {w : InfinitePlace K} (hw : w.IsReal)
    (x : torsion K) : (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  classical
  -- A root of unity of order greater than `2` would leave no real place.
  have hpos : nrRealPlaces K ≠ 0 := by
    have : Nonempty {w : InfinitePlace K // w.IsReal} := ⟨⟨w, hw⟩⟩
    exact Fintype.card_ne_zero
  by_cases! hc : 2 < orderOf (x : (𝓞 K)ˣ)
  · -- The order of `x` in `K` is its order as a unit.
    rw [← orderOf_units,
      ← orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom RingOfIntegers.coe_injective] at hc
    exact absurd (IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf _))
      hpos
  · interval_cases hi : orderOf (x : (𝓞 K)ˣ)
    · exact absurd hi (orderOf_pos_iff.2 ((CommGroup.mem_torsion x.val).1 x.property)).ne'
    · exact Or.inl (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, Units.val_neg, Units.val_one, hi]

/-- In a number field with a real infinite place, the torsion order is `2`. -/
theorem torsionOrder_eq_two_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    torsionOrder K = 2 := by
  classical
  let := Fintype.ofFinite (torsion K)
  rw [torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact torsion_eq_one_or_neg_one_of_isReal hw x

omit [NumberField K] in
/-- In a number field with torsion order `2`, every torsion unit is `1` or `-1`. -/
theorem torsion_eq_one_or_neg_one_of_torsionOrder_eq_two (h : torsionOrder K = 2)
    (x : torsion K) : (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  have hx : ((x : (𝓞 K)ˣ) : 𝓞 K) * ((x : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
    rw [← Units.val_mul, ← sq, ← h, pow_torsionOrder_eq_one K x.property, Units.val_one]
  rcases mul_self_eq_one_iff.mp hx with hx | hx
  · exact .inl (Units.ext hx)
  · exact .inr (Units.ext hx)

end TauCeti.NumberField.Units

namespace TauCeti.NumberField.Units

section HalfTorsionOrder

open Module

variable (K : Type*) [Field K]

/-- Half the number of roots of unity of a field `K`, as a rational number (meaningful mainly for
number fields). For an imaginary quadratic field this is the unit index `u = #(𝓞_K^× / {±1})` of
the Gross–Zagier formula (`halfTorsionOrder_eq_index_zpowers_neg_one`). For a real quadratic
field the unit group is infinite and this is not that index. -/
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

end HalfTorsionOrder

end TauCeti.NumberField.Units
