/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Units of the order of conductor `f` in an imaginary quadratic field

For the distinguished units of the Gaussian and Eisenstein quadratic algebras, see
`TauCeti.Algebra.QuadraticAlgebra.Units`.

Let `K` be an imaginary quadratic field and `O_f = ℤ + f 𝓞 K` its order of conductor `f`. By
`TauCeti.GlobalNumberFields.NumberFieldOrder.eq_one_or_eq_neg_one_of_mem_intAddMulOrder` (which
holds in every number field), for `f > 1` the only roots of unity lying in `O_f` are `±1`.

Every unit of an imaginary quadratic field is a root of unity, so the image of the units of
`O_f` in `(𝓞 K)ˣ` is `{1, -1}` when `f > 1`. Its index `[(𝓞 K)ˣ : O_fˣ]` is therefore half the
number `w` of roots of unity of `K`: it is `3` for discriminant `-3`, `2` for discriminant `-4`
and `1` otherwise, and it is `1` for `f = 1`. This is the unit index in the class number formula
`h(O_f) = h_K f / [(𝓞 K)ˣ : O_fˣ] · ∏_{p ∣ f} (1 - (D / p) / p)` for orders.

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.coe_range_unitsMap_intAddMulOrder`: in an
  imaginary quadratic field, the units of `ℤ + f 𝓞 K` with `f > 1` are `±1`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.card_units_intAddMulOrder`: in an imaginary
  quadratic field, the order `ℤ + f 𝓞 K` with `f > 1` has exactly two units.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.index_range_unitsMap_intAddMulOrder_mul_two`: for
  `f > 1`, twice the unit index `[(𝓞 K)ˣ : O_fˣ]` is the number of roots of unity of `K`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.index_range_unitsMap_intAddMulOrder`: the unit
  index is `1` for `f = 1`, and for `f > 1` it is `2` if `disc K = -4`, `3` if `disc K = -3` and
  `1` otherwise.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Theorem 7.24 (the class number formula for
  orders, in which this unit index appears).
-/

public section

open NumberField NumberField.Units Module
open TauCeti.NumberField.Units
  (torsion_eq_top_of_isTotallyComplex torsionOrder_eq_of_finrank_eq_two)
open scoped NumberField

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {f : ℕ} [NeZero f]

/-- **The units of `ℤ + f 𝓞 K` are `±1`.** In an imaginary quadratic field, the image of the units
of the order of conductor `f > 1` in `(𝓞 K)ˣ` is `{1, -1}`. -/
theorem coe_range_unitsMap_intAddMulOrder [IsTotallyComplex K] (hK : finrank ℚ K = 2)
    (hf : 1 < f) :
    ((Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range : Set (𝓞 K)ˣ) = {1, -1} := by
  ext u
  simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact eq_one_or_eq_neg_one_of_mem_intAddMulOrder hf
      (torsion_eq_top_of_isTotallyComplex hK ▸ Subgroup.mem_top _)
      (w : (intAddMulOrder K f).toRingOfIntegers).property
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, Units.ext (by simp)⟩

/-- **The order `ℤ + f 𝓞 K` has two units.** In an imaginary quadratic field, the order of
conductor `f > 1` has exactly the two units `±1`. -/
@[simp]
theorem card_units_intAddMulOrder [IsTotallyComplex K] (hK : finrank ℚ K = 2) (hf : 1 < f) :
    Nat.card (intAddMulOrder K f).toRingOfIntegersˣ = 2 := by
  have hne : (1 : (𝓞 K)ˣ) ≠ -1 := by
    intro h
    have := congrArg (fun v : (𝓞 K)ˣ ↦ ((v : 𝓞 K) : K)) h
    norm_num at this
  set φ : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K :=
    ((intAddMulOrder K f).toRingOfIntegers.val : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)
  rw [Nat.card_congr (MonoidHom.ofInjective (Units.map_injective (f := φ)
      Subtype.val_injective)).toEquiv, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq,
    coe_range_unitsMap_intAddMulOrder hK hf, Set.ncard_pair hne]

/-- **The unit index of `ℤ + f 𝓞 K` is `w / 2`.** In an imaginary quadratic field with `w` roots
of unity, the units of the order of conductor `f > 1` have index `w / 2` in `(𝓞 K)ˣ`. -/
theorem index_range_unitsMap_intAddMulOrder_mul_two [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (hf : 1 < f) :
    (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index * 2 = torsionOrder K := by
  set φ : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K :=
    ((intAddMulOrder K f).toRingOfIntegers.val : (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)
  rw [← card_units_intAddMulOrder hK hf, Nat.card_congr (MonoidHom.ofInjective
      (Units.map_injective (f := φ) Subtype.val_injective)).toEquiv, Subgroup.index_mul_card,
    torsionOrder, torsion_eq_top_of_isTotallyComplex hK, Subgroup.card_top]

/-- **The unit index of the order of conductor `f`.** In an imaginary quadratic field `K`, the
index `[(𝓞 K)ˣ : O_fˣ]` of the units of `O_f = ℤ + f 𝓞 K` is `1` for `f = 1`; for `f > 1` it is
`2` if `disc K = -4`, `3` if `disc K = -3`, and `1` otherwise. -/
@[simp]
theorem index_range_unitsMap_intAddMulOrder [IsTotallyComplex K] (hK : finrank ℚ K = 2) :
    (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index =
      if f = 1 then 1
      else if NumberField.discr K = -4 then 2 else if NumberField.discr K = -3 then 3 else 1 := by
  split_ifs with hf h4 h3
  · subst hf
    simp
  all_goals
    have hf' : 1 < f := by
      have := NeZero.ne f
      omega
    have := index_range_unitsMap_intAddMulOrder_mul_two hK hf'
    rw [torsionOrder_eq_of_finrank_eq_two hK] at this
    split_ifs at this
    omega

end TauCeti.GlobalNumberFields.NumberFieldOrder
