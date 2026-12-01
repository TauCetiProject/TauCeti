/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Derivatives of fractional-linear maps

The fractional-linear map `w ↦ (k w + l) / (m w + n)` has first and second derivatives
`(k n - l m) / (m w + n) ^ 2` and `-2 m (k n - l m) / (m w + n) ^ 3` where `m w + n ≠ 0`, and
explicit algebraic inverse `z ↦ (n z - l) / (k - m z)` when `k n - l m ≠ 0`.

## Main results

* `TauCeti.hasDerivAt_mul_add_div_mul_add`, `TauCeti.hasDerivAt_deriv_mul_add_div_mul_add`: the
  first and second derivatives of the fractional-linear map `w ↦ (k w + l) / (m w + n)`.
* `TauCeti.mul_mobiusInv_add`, `TauCeti.sub_mul_mobius`, `TauCeti.mobius_comp_mobiusInv`,
  `TauCeti.mobiusInv_comp_mobius`: denominator and two-sided inverse identities for the
  fractional-linear map `ζ ↦ (k ζ + l) / (m ζ + n)` and `z ↦ (n z - l) / (k - m z)`.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k l m n z : 𝕜}

/-- The derivative of the fractional-linear map `w ↦ (k w + l) / (m w + n)` at a point `z` with
`m z + n ≠ 0` is `(k n - l m) / (m z + n) ^ 2`. -/
theorem hasDerivAt_mul_add_div_mul_add (hz : m * z + n ≠ 0) :
    HasDerivAt (fun w ↦ (k * w + l) / (m * w + n)) ((k * n - l * m) / (m * z + n) ^ 2) z := by
  refine ((((hasDerivAt_id z).const_mul k).add_const l).div
    (((hasDerivAt_id z).const_mul m).add_const n) hz).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The derivative of the fractional-linear map `w ↦ (k w + l) / (m w + n)`, as a function, has
derivative `-2 m (k n - l m) / (m z + n) ^ 3` at a point `z` with `m z + n ≠ 0`. -/
theorem hasDerivAt_deriv_mul_add_div_mul_add (hz : m * z + n ≠ 0) :
    HasDerivAt (deriv fun w ↦ (k * w + l) / (m * w + n))
      (-2 * m * (k * n - l * m) / (m * z + n) ^ 3) z := by
  -- Near `z` the denominator stays nonzero, so the derivative is `(k n - l m) / (m w + n) ^ 2`.
  have hopen : IsOpen {w : 𝕜 | m * w + n ≠ 0} :=
    isOpen_ne_fun (continuous_const.mul continuous_id |>.add continuous_const) continuous_const
  have hev : (fun w ↦ (k * n - l * m) / (m * w + n) ^ 2) =ᶠ[𝓝 z]
      deriv fun w ↦ (k * w + l) / (m * w + n) :=
    Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw ↦
      (hasDerivAt_mul_add_div_mul_add hw).deriv.symm
  refine (((hasDerivAt_const z (k * n - l * m)).div
    ((((hasDerivAt_id z).const_mul m).add_const n).pow 2)
    (pow_ne_zero 2 hz)).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [id, Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

section Algebra

variable {𝕜' : Type*} [Field 𝕜'] {k l m n z ζ c : 𝕜'}

/-- Denominator transformation for the inverse fractional-linear map:
`m * ((n * z - l) / (k - m * z)) + n = (k * n - l * m) / (k - m * z)`. -/
theorem mul_mobiusInv_add (hz : k - m * z ≠ 0) :
    m * ((n * z - l) / (k - m * z)) + n = (k * n - l * m) / (k - m * z) := by
  rw [eq_div_iff hz, add_mul, mul_div_assoc', div_mul_cancel₀ _ hz]; ring

/-- Denominator transformation for the forward fractional-linear map:
`k - m * ((k * ζ + l) / (m * ζ + n)) = (k * n - l * m) / (m * ζ + n)`. -/
theorem sub_mul_mobius (hζ : m * ζ + n ≠ 0) :
    k - m * ((k * ζ + l) / (m * ζ + n)) = (k * n - l * m) / (m * ζ + n) := by
  rw [eq_div_iff hζ, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hζ]; ring

/-- Right-inverse identity for fractional-linear maps: when `k * n - l * m ≠ 0` and
`k - m * z ≠ 0`, applying `ζ ↦ (k * ζ + l) / (m * ζ + n)` to `(n * z - l) / (k - m * z)`
returns `z`. -/
theorem mobius_comp_mobiusInv (hD : k * n - l * m ≠ 0) (hz : k - m * z ≠ 0) :
    (k * ((n * z - l) / (k - m * z)) + l) / (m * ((n * z - l) / (k - m * z)) + n) = z := by
  have hnum : k * ((n * z - l) / (k - m * z)) + l = (k * n - l * m) * z / (k - m * z) := by
    rw [eq_div_iff hz, add_mul, mul_div_assoc', div_mul_cancel₀ _ hz]; ring
  rw [mul_mobiusInv_add hz, hnum, div_div_div_cancel_right₀ hz, mul_div_cancel_left₀ z hD]

/-- Left-inverse identity for fractional-linear maps: when `k * n - l * m ≠ 0` and
`m * ζ + n ≠ 0`, applying `z ↦ (n * z - l) / (k - m * z)` to `(k * ζ + l) / (m * ζ + n)`
returns `ζ`. -/
theorem mobiusInv_comp_mobius (hD : k * n - l * m ≠ 0) (hζ : m * ζ + n ≠ 0) :
    (n * ((k * ζ + l) / (m * ζ + n)) - l) / (k - m * ((k * ζ + l) / (m * ζ + n))) = ζ := by
  have hnum : n * ((k * ζ + l) / (m * ζ + n)) - l = (k * n - l * m) * ζ / (m * ζ + n) := by
    rw [eq_div_iff hζ, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hζ]; ring
  rw [sub_mul_mobius hζ, hnum, div_div_div_cancel_right₀ hζ, mul_div_cancel_left₀ ζ hD]

/-- Difference between a fractional-linear image and a point `c`. -/
theorem mobius_sub_const (hζ : m * ζ + n ≠ 0) :
    (k * ζ + l) / (m * ζ + n) - c = ((k - m * c) * ζ - (n * c - l)) / (m * ζ + n) := by
  rw [eq_div_iff hζ, sub_mul, div_mul_cancel₀ _ hζ]; ring

/-- Difference between `ζ` and the inverse fractional-linear image of `c`. -/
theorem sub_mobiusInv (hc : k - m * c ≠ 0) :
    ζ - (n * c - l) / (k - m * c) = ((k - m * c) * ζ - (n * c - l)) / (k - m * c) := by
  rw [eq_div_iff hc, sub_mul, div_mul_cancel₀ _ hc]; ring

end Algebra

end TauCeti
