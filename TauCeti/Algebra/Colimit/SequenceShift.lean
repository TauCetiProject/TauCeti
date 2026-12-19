/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import TauCeti.Algebra.DirectSum.Shift

/-!
# Injectivity of the shift on the direct sum of a sequence

Let `P` be a sequence of additive commutative groups `P i`, with additive transition maps
`t i : P i →ₗ[ℤ] P (i + 1)`. The shift `DirectSum.shiftLinearMap 1 t` on the finite-support
direct sum `DirectSum ℕ P` sends the summand `P i` into the summand `P (i + 1)` through `t i`.
The map `x ↦ x - shift x` is injective on this direct sum.

## Main results

* `TauCeti.DirectLimit.injective_id_sub_shiftLinearMap`: the map `x ↦ x - shift x` is injective.

## References

* The statement is elementary additive algebra. It uses no external result.
-/

public section

namespace TauCeti.DirectLimit

variable {P : ℕ → Type*} [∀ i, AddCommGroup (P i)]

/-- The map `x ↦ x - shift x` on a direct sum of a sequence of groups is injective. The shift
sends the summand `P i` into the summand `P (i + 1)` through the additive map `t i`. -/
theorem injective_id_sub_shiftLinearMap (t : ∀ i, P i →ₗ[ℤ] P (i + 1)) :
    Function.Injective ((LinearMap.id : DirectSum ℕ P →ₗ[ℤ] DirectSum ℕ P) -
      DirectSum.shiftLinearMap 1 t) := by
  -- The shift of the inclusion of a summand is the inclusion of its image.
  have shift_of (j : ℕ) (x : P j) :
      DirectSum.shiftLinearMap 1 t (DirectSum.of P j x) = DirectSum.of P (j + 1) (t j x) :=
    DirectSum.shiftLinearMap_lof 1 t j x
  -- The shifted element has value `0` at index `0`, because no summand maps there.
  have shift_apply_zero (z : DirectSum ℕ P) : DirectSum.shiftLinearMap 1 t z 0 = 0 := by
    induction z using DirectSum.induction_on
    · simp
    · rename_i j x
      rw [shift_of]
      exact DirectSum.of_eq_of_ne (j + 1) 0 (t j x) (by omega)
    · rename_i u v hu hv
      simp only [map_add, DirectSum.add_apply, hu, hv, add_zero]
  -- At index `i + 1` the shifted element is the image of the value at index `i`.
  have shift_apply_succ (z : DirectSum ℕ P) (i : ℕ) :
      DirectSum.shiftLinearMap 1 t z (i + 1) = t i (z i) := by
    induction z using DirectSum.induction_on
    · simp
    · rename_i j x
      rw [shift_of]
      by_cases h : i = j
      · subst h
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne (j + 1) (i + 1) (t j x) (by omega),
          DirectSum.of_eq_of_ne j i x h, map_zero]
    · rename_i u v hu hv
      simp only [map_add, DirectSum.add_apply, hu, hv]
  rw [injective_iff_map_eq_zero]
  intro z hz
  -- By the definition of the difference of linear maps, `hz` says `z - shift z = 0`.
  simp only [LinearMap.sub_apply, LinearMap.id_apply] at hz
  have fixed : z = DirectSum.shiftLinearMap 1 t z := sub_eq_zero.mp hz
  have coord_zero : ∀ i : ℕ, z i = 0 := by
    intro i
    induction i with
    | zero => rw [fixed, shift_apply_zero]
    | succ i ih =>
      have step : z (i + 1) = DirectSum.shiftLinearMap 1 t z (i + 1) :=
        congrArg (fun w : DirectSum ℕ P => w (i + 1)) fixed
      rw [step, shift_apply_succ, ih, map_zero]
  apply DirectSum.ext
  intro i
  rw [coord_zero i, DirectSum.zero_apply]

end TauCeti.DirectLimit
