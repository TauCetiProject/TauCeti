/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Data.Int.Range
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Data.Int.DivMod

/-!
# Periodic functions on `ℤ`

A function on `ℤ` of period `d` is the same as a tuple indexed by `Fin d`. This file extends such a
tuple periodically to `ℤ`, and computes lists of values and products of a periodic function over
the intervals of integers `Int.range a b`.

For functions which change by a constant after a period, see `AddConstMap.extendFin`.

## Main definitions

* `TauCeti.periodicExtension x`: the periodic extension of a tuple to `ℤ`.

## Main results

* `TauCeti.periodicExtension_comp_natCast`: a function of period `d` is the periodic extension of
  its values at `0, …, d - 1`.
* `Int.divModEquiv_natCast`, `Int.divModEquiv_add_natCast`: quotient and remainder by `d` of `r < d`
  and of `i + d`.
* `Int.prod_map_range_natCast`: a product over `Int.range` as a product over `Finset.Ico`.
* `Function.Periodic.map_intRange_add_add`: translating an interval by a period does not change the
  list of values.
* `Function.Periodic.prod_map_intRange_add`: in a commutative monoid, the product over any interval of
  length `d` is the product over `0, …, d - 1`.
-/

public section

namespace Int

/-- The quotient of `r < d` by `d` is `0` and its remainder is `r`. -/
lemma divModEquiv_natCast {d : ℕ} [NeZero d] (r : Fin d) : divModEquiv d (r : ℕ) = (0, r) := by
  rw [← Equiv.eq_symm_apply, divModEquiv_symm_apply, zero_mul, zero_add]

/-- Adding `d` to an integer raises its quotient by `d` by one and keeps its remainder. -/
lemma divModEquiv_add_natCast {d : ℕ} [NeZero d] (i : ℤ) :
    divModEquiv d (i + d) = ((divModEquiv d i).1 + 1, (divModEquiv d i).2) := by
  have h := (divModEquiv d).symm_apply_apply i
  rw [divModEquiv_symm_apply] at h
  rw [← Equiv.eq_symm_apply, divModEquiv_symm_apply, add_one_mul, add_right_comm, h]

/-- The product of the values of `f` over the integers in `[k, l)`, for natural numbers `k` and `l`,
as a product over `Finset.Ico k l`. -/
@[to_additive /-- The sum of the values of `f` over the integers in `[k, l)`, for natural numbers `k`
and `l`, as a sum over `Finset.Ico k l`. -/]
lemma prod_map_range_natCast {M : Type*} [CommMonoid M] (f : ℤ → M) (k l : ℕ) :
    ((range k l).map f).prod = ∏ i ∈ Finset.Ico k l, f i := by
  rw [Finset.prod_Ico_eq_prod_range, ← List.toFinset_range, List.prod_toFinset _ List.nodup_range]
  simp [range, Function.comp_def]

end Int

namespace TauCeti

variable {M N : Type*} {d : ℕ} [NeZero d]

/-- The extension of a tuple `(x₀, …, x_{d-1})` to a function on `ℤ` of period `d`. -/
def periodicExtension (x : Fin d → M) (i : ℤ) : M :=
  x (Int.divModEquiv d i).2

/-- The value of the periodic extension at `i` is the entry of `x` at the remainder of `i`. -/
lemma periodicExtension_apply (x : Fin d → M) (i : ℤ) :
    periodicExtension x i = x (Int.divModEquiv d i).2 :=
  (rfl)

/-- The periodic extension has period `d`. -/
lemma periodic_periodicExtension (x : Fin d → M) :
    Function.Periodic (periodicExtension x) (d : ℤ) := fun i ↦ by
  rw [periodicExtension_apply, Int.divModEquiv_add_natCast, periodicExtension_apply]

/-- The periodic extension agrees with `x` on `0, …, d - 1`. -/
@[simp]
lemma periodicExtension_natCast (x : Fin d → M) (r : Fin d) :
    periodicExtension x (r : ℕ) = x r := by
  rw [periodicExtension_apply, Int.divModEquiv_natCast]

/-- The entry before `x₀` in the periodic extension is the last entry of `x`. -/
@[simp]
lemma periodicExtension_neg_one {n : ℕ} (x : Fin (n + 1) → M) :
    periodicExtension x (-1) = x (Fin.last n) := by
  rw [← periodic_periodicExtension x, ← periodicExtension_natCast x]
  simp

/-- A function on `ℤ` of period `d` is the periodic extension of its values at `0, …, d - 1`. -/
lemma periodicExtension_comp_natCast {f : ℤ → M} (hf : Function.Periodic f (d : ℤ)) :
    periodicExtension (fun r : Fin d ↦ f (r : ℕ)) = f := by
  ext i
  have h := (Int.divModEquiv d).symm_apply_apply i
  rw [Int.divModEquiv_symm_apply, add_comm] at h
  rw [periodicExtension_apply, ← hf.int_mul (Int.divModEquiv d i).1, Int.cast_id, h]

/-- Applying a map to every entry commutes with the periodic extension. -/
lemma comp_periodicExtension (φ : M → N) (x : Fin d → M) :
    φ ∘ periodicExtension x = periodicExtension (φ ∘ x) := (rfl)

end TauCeti

namespace Function.Periodic

variable {M : Type*}

/-- Translating an interval of integers by a period of `f` does not change the list of values of
`f`. -/
lemma map_intRange_add_add {f : ℤ → M} {c : ℤ} (hf : Periodic f c) (a b : ℤ) :
    (Int.range (a + c) (b + c)).map f = (Int.range a b).map f := by
  rw [← Int.map_add_right_range, List.map_map]
  exact List.map_congr_left fun i _ ↦ hf i

/-- In a commutative monoid, the product of the values of a function of period `d` over any interval
of `d` integers is the product over `0, …, d - 1`. -/
@[to_additive /-- In an additive commutative monoid, the sum of the values of a function of period
`d` over any interval of `d` integers is the sum over `0, …, d - 1`. -/]
lemma prod_map_intRange_add [CommMonoid M] {f : ℤ → M} {d : ℕ} (hf : Periodic f (d : ℤ)) (a : ℤ) :
    ((Int.range a (a + d)).map f).prod = ∏ r : Fin d, f (r : ℕ) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [Int.range_eq_nil.2]
  obtain ⟨k, -, q, rfl⟩ := Int.exists_lt_eq_add_mul hd a
  have hk : Periodic (fun i : ℕ ↦ f i) d := fun i ↦ by simpa using hf i
  have hq : Periodic f (d * q) := by simpa [mul_comm] using hf.int_mul q
  rw [add_right_comm, hq.map_intRange_add_add, ← Nat.cast_add, Int.prod_map_range_natCast,
    Finset.prod_Ico_add_of_periodic hk, Finset.prod_range]

end Function.Periodic
