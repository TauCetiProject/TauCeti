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

* `Function.Periodic.periodicExtension_eq`: a function of period `d` is the periodic extension of
  its values at `0, …, d - 1`.
* `Function.Periodic.map_intRange_add_add`: translating an interval by a period does not change the
  list of values.
* `Function.Periodic.isRotated_map_intRange_add`: the values on any interval of length `d` are those
  at `0, …, d - 1`, up to rotation.
* `Function.Periodic.prod_map_intRange_add`: in a commutative monoid, the product over any interval
  of length `d` is the product over `0, …, d - 1`.
* `Function.Periodic.prod_range_natCast_add`: shifting the index by an integer does not change the
  product over `Finset.range d`.
-/

public section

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

/-- Applying a map to every entry commutes with the periodic extension. -/
lemma comp_periodicExtension (φ : M → N) (x : Fin d → M) :
    φ ∘ periodicExtension x = periodicExtension (φ ∘ x) := (rfl)

end TauCeti

namespace Function.Periodic

variable {M : Type*}

/-- A function on `ℤ` of period `d` is the periodic extension of its values at `0, …, d - 1`. -/
lemma periodicExtension_eq {f : ℤ → M} {d : ℕ} [NeZero d] (hf : Periodic f (d : ℤ)) :
    TauCeti.periodicExtension (fun r : Fin d ↦ f (r : ℕ)) = f := by
  ext i
  have h := (Int.divModEquiv d).symm_apply_apply i
  rw [Int.divModEquiv_symm_apply, add_comm] at h
  rw [TauCeti.periodicExtension_apply, ← hf.int_mul (Int.divModEquiv d i).1, Int.cast_id, h]

/-- Translating an interval of integers by a period of `f` does not change the list of values of
`f`. -/
lemma map_intRange_add_add {f : ℤ → M} {c : ℤ} (hf : Periodic f c) (a b : ℤ) :
    (Int.range (a + c) (b + c)).map f = (Int.range a b).map f := by
  rw [← Int.map_add_right_range, List.map_map]
  exact List.map_congr_left fun i _ ↦ hf i

/-- The list of values of a function of period `d` over any interval of `d` integers is a rotation
of the list of its values at `0, …, d - 1`. -/
lemma isRotated_map_intRange_add {f : ℤ → M} {d : ℕ} (hf : Periodic f (d : ℤ)) (a : ℤ) :
    ((Int.range a (a + d)).map f).IsRotated (List.ofFn fun r : Fin d ↦ f (r : ℕ)) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [Int.range_eq_nil.2]
  obtain ⟨k, hk, q, rfl⟩ := Int.exists_lt_eq_add_mul hd a
  have hq : Periodic f (d * q) := by simpa [mul_comm] using hf.int_mul q
  have h₀ : (Int.range 0 d).map f = List.ofFn fun r : Fin d ↦ f (r : ℕ) := by
    simp [Int.range, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, Function.comp_def]
  have h₁ : (Int.range d (k + d)).map f = (Int.range 0 k).map f := by
    simpa using hf.map_intRange_add_add 0 k
  rw [add_right_comm, hq.map_intRange_add_add, ← h₀,
    ← Int.range_append_range (a := k) (b := d) (by omega) (by omega),
    ← Int.range_append_range (a := 0) (b := k) (by omega) (by omega),
    List.map_append, List.map_append, h₁]
  exact List.isRotated_append

/-- In a commutative monoid, the product of the values of a function of period `d` over any interval
of `d` integers is the product over `0, …, d - 1`. -/
@[to_additive /-- In an additive commutative monoid, the sum of the values of a function of period
`d` over any interval of `d` integers is the sum over `0, …, d - 1`. -/]
lemma prod_map_intRange_add [CommMonoid M] {f : ℤ → M} {d : ℕ} (hf : Periodic f (d : ℤ)) (a : ℤ) :
    ((Int.range a (a + d)).map f).prod = ∏ r : Fin d, f (r : ℕ) := by
  rw [(hf.isRotated_map_intRange_add a).perm.prod_eq, List.prod_ofFn]

/-- Shifting the index by an integer does not change the product of a function of period `d` on `ℤ`
over `0, …, d - 1`. -/
@[to_additive /-- Shifting the index by an integer does not change the sum of a function of period
`d` on `ℤ` over `0, …, d - 1`. -/]
lemma prod_range_natCast_add [CommMonoid M] {f : ℤ → M} {d : ℕ} (hf : Periodic f (d : ℤ)) (a : ℤ) :
    ∏ j ∈ Finset.range d, f (j + a) = ∏ j ∈ Finset.range d, f j := by
  rw [Finset.prod_range fun j : ℕ ↦ f j, ← hf.prod_map_intRange_add a, Finset.prod_range,
    ← List.prod_ofFn]
  simp [Int.range, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, Function.comp_def, add_comm]

end Function.Periodic
