/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Jones loop value

For a unit `a` of a commutative ring, `TauCeti.TemperleyLieb.jonesDelta a = -(a ^ 2 + a⁻¹ ^ 2)` is
the loop value of the Temperley–Lieb algebras and of the Temperley–Lieb category at which the
Kauffman crossing `a • 1 + a⁻¹ • e` is invertible, with inverse `a⁻¹ • 1 + a • e`.

## Main results

* `TauCeti.TemperleyLieb.jonesDelta_inv`: the loop value is unchanged by inverting the unit.
* `Units.val_neg_sq_add_val_inv_neg_sq`: the loop value `q + q⁻¹` at `q = -a²` is `-a² - a⁻²`.
* `TauCeti.TemperleyLieb.jonesDelta_mul_of_sq_eq_neg_one`: multiplying the unit by a square root of
  `-1` changes the sign of the loop value.
* `TauCeti.TemperleyLieb.mul_jonesDelta_add_inv` and `TauCeti.TemperleyLieb.inv_mul_jonesDelta_add`:
  closing up the two smoothings of a positive or negative crossing multiplies by `-a ^ 3` or by its
  inverse.
-/

public section

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R]

/-- The loop value `-(a ^ 2 + a⁻¹ ^ 2)` at which the Jones representation is defined. -/
def jonesDelta (a : Rˣ) : R := -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2)

/-- The defining equation of the Jones loop value. -/
@[simp]
theorem jonesDelta_def (a : Rˣ) :
    jonesDelta a = -((a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2) := (rfl)

/-- The Jones loop value is symmetric in `a` and `a⁻¹`, which is what lets the two coefficients
of a crossing be swapped. -/
theorem jonesDelta_eq_neg_inv_sq_add_sq (a : Rˣ) :
    jonesDelta a = -((((a⁻¹ : Rˣ) : R)) ^ 2 + (a : R) ^ 2) := by
  rw [jonesDelta_def]
  ring

/-- The Jones loop value is unchanged by inverting the unit. -/
theorem jonesDelta_inv (a : Rˣ) : jonesDelta a⁻¹ = jonesDelta a := by
  rw [jonesDelta_def, inv_inv, ← jonesDelta_eq_neg_inv_sq_add_sq]

-- High priority for the next two lemmas: the simp lemma `jonesDelta_def` applies too.
/-- The Jones loop value at `a = 1` is `-2`. -/
@[simp high]
theorem jonesDelta_one : jonesDelta (1 : Rˣ) = -2 := by
  rw [jonesDelta_def, inv_one, Units.val_one]
  norm_num

/-- The Jones loop value at `a = -1` is `-2`. -/
@[simp high]
theorem jonesDelta_neg_one : jonesDelta (-1 : Rˣ) = -2 := by
  rw [jonesDelta_def, inv_neg_one, Units.val_neg, Units.val_one]
  norm_num

/-- The Jones loop value is `p + p⁻¹` for the unit `p = -a⁻²`, which is the Hecke parameter whose
Temperley-Lieb quotient carries the Jones representation
(`TauCeti.TypeAHeckeAlgebra.toTemperleyLieb_braidHom`). -/
theorem jonesDelta_eq_add_inv (a : Rˣ) :
    jonesDelta a = ((-a⁻¹ ^ 2 : Rˣ) : R) + ((-a⁻¹ ^ 2 : Rˣ)⁻¹ : Rˣ) := by
  simp only [jonesDelta_def, Units.val_neg, inv_neg, Units.val_pow_eq_pow_val, inv_pow, inv_inv]
  rw [← inv_pow, Units.val_pow_eq_pow_val]
  ring

/-- The loop values `q + q⁻¹` at `q = -a²` and `-a² - a⁻²` agree. -/
theorem _root_.Units.val_neg_sq_add_val_inv_neg_sq (a : Rˣ) :
    ((-a ^ 2 : Rˣ) : R) + (((-a ^ 2)⁻¹ : Rˣ) : R) = -(a : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 2 := by
  rw [_root_.inv_neg, ← _root_.inv_pow, Units.val_neg, Units.val_neg, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← sub_eq_add_neg]

/-- The Jones loop value is `-(q + q⁻¹)` for the unit `q = a ^ 2`, the form in which the Markov
trace `TauCeti.TemperleyLieb.markovTrace` is built. -/
theorem jonesDelta_eq_neg_sq_add_inv_sq (a : Rˣ) :
    jonesDelta a = -((↑(a ^ 2) : R) + ((a ^ 2)⁻¹ : Rˣ)) := by
  simp

/-- The two smoothings of a positive crossing on a new strand, closed up by the Markov trace,
contribute `a * δ + a⁻¹ = -a ^ 3`. -/
theorem mul_jonesDelta_add_inv (a : Rˣ) :
    (a : R) * jonesDelta a + ((a⁻¹ : Rˣ) : R) = ((-a ^ 3 : Rˣ) : R) := by
  simp only [jonesDelta_def, Units.val_neg, Units.val_pow_eq_pow_val]
  linear_combination (-((a⁻¹ : Rˣ) : R)) * a.mul_inv

/-- The two smoothings of a negative crossing on a new strand, closed up by the Markov trace,
contribute `a⁻¹ * δ + a = -a⁻¹ ^ 3`. -/
theorem inv_mul_jonesDelta_add (a : Rˣ) :
    ((a⁻¹ : Rˣ) : R) * jonesDelta a + (a : R) = ((-a ^ 3 : Rˣ)⁻¹ : Rˣ) := by
  have h := mul_jonesDelta_add_inv a⁻¹
  rw [jonesDelta_inv, inv_inv] at h
  rw [h, inv_neg, inv_pow]

/-- If `s ^ 2 = -1`, then the loop value of `s * a` is the opposite of that of `a`. -/
theorem jonesDelta_mul_of_sq_eq_neg_one {s : Rˣ} (hs : (s : R) ^ 2 = -1) (a : Rˣ) :
    jonesDelta (s * a) = -jonesDelta a := by
  have hs' : ((s⁻¹ : Rˣ) : R) ^ 2 = -1 := by
    have h : s ^ 2 = -1 := Units.ext (by simpa using hs)
    rw [← Units.val_pow_eq_pow_val, inv_pow, h, inv_neg, inv_one, Units.val_neg, Units.val_one]
  simp only [jonesDelta_def, mul_inv, Units.val_mul, mul_pow, hs, hs']
  ring

/-- If `s ^ 2 = -1` and `δ` is the opposite of the loop value of `a`, then `δ` is the loop value of
`s * a`. -/
theorem eq_jonesDelta_mul_of_add_eq_zero {δ δ' : R} {s a : Rˣ} (hs : (s : R) ^ 2 = -1)
    (hA : δ' = jonesDelta a) (h : δ + δ' = 0) : δ = jonesDelta (s * a) := by
  rw [jonesDelta_mul_of_sq_eq_neg_one hs, ← hA, eq_neg_of_add_eq_zero_left h]

end TauCeti.TemperleyLieb
