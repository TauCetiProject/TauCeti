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
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Derivatives of fractional-linear maps

The fractional-linear map `w ↦ (k w + l) / (m w + n)` has first and second derivatives
`(k n - l m) / (m w + n) ^ 2` and `-2 m (k n - l m) / (m w + n) ^ 3` where `m w + n ≠ 0`, and
these give the first two derivatives of a composite `f ∘ T` by the chain rule.

## Main results

* `TauCeti.hasDerivAt_mul_add_div_mul_add`, `TauCeti.hasDerivAt_deriv_mul_add_div_mul_add`: the
  first and second derivatives of the fractional-linear map `w ↦ (k w + l) / (m w + n)`.
* `TauCeti.hasDerivAt_div_sub_one`: the derivative of the involution `w ↦ w / (w - 1)`.
* `TauCeti.deriv_comp_mul_add_div_mul_add`, `TauCeti.hasDerivAt_deriv_comp_mul_add_div_mul_add`:
  the first and second derivatives of `w ↦ f ((k w + l) / (m w + n))`.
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

/-- The derivative of `w ↦ w / (w - 1)` at a point `z ≠ 1` is `-((z - 1) ^ 2)⁻¹`. -/
theorem hasDerivAt_div_sub_one (hz : z ≠ 1) :
    HasDerivAt (fun w ↦ w / (w - 1)) (-((z - 1) ^ 2)⁻¹) z := by
  simpa only [one_mul, zero_mul, add_zero, neg_zero, neg_div, one_div, sub_eq_add_neg] using
    hasDerivAt_mul_add_div_mul_add (k := 1) (l := 0) (m := 1) (n := -1) (z := z)
      (by simpa only [one_mul, sub_eq_add_neg] using sub_ne_zero.2 hz)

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

/-- **The chain rule through a fractional-linear map.** At a point `z` with `m z + n ≠ 0`, if `f`
is differentiable at `T z` for `T w = (k w + l) / (m w + n)`, then the derivative of `f ∘ T` at
`z` is `f′(T z) (k n - l m) / (m z + n) ^ 2`. -/
theorem deriv_comp_mul_add_div_mul_add {f : 𝕜 → 𝕜} (hz : m * z + n ≠ 0)
    (hf : DifferentiableAt 𝕜 f ((k * z + l) / (m * z + n))) :
    deriv (fun w ↦ f ((k * w + l) / (m * w + n))) z =
      deriv f ((k * z + l) / (m * z + n)) * ((k * n - l * m) / (m * z + n) ^ 2) :=
  (hf.hasDerivAt.comp z (hasDerivAt_mul_add_div_mul_add hz)).deriv

/-- **The second-order chain rule through a fractional-linear map.** At a point `z` with
`m z + n ≠ 0`, if `f` is differentiable near `T z` for `T w = (k w + l) / (m w + n)` and `f′` is
differentiable at `T z`, then the derivative of `f ∘ T`, as a function, has derivative
`f′′(T z) T′(z) ^ 2 + f′(T z) T′′(z)` at `z`, with `T′(z) = (k n - l m) / (m z + n) ^ 2` and
`T′′(z) = -2 m (k n - l m) / (m z + n) ^ 3`. -/
theorem hasDerivAt_deriv_comp_mul_add_div_mul_add {f : 𝕜 → 𝕜} (hz : m * z + n ≠ 0)
    (hf : ∀ᶠ w in 𝓝 ((k * z + l) / (m * z + n)), DifferentiableAt 𝕜 f w)
    (hf' : DifferentiableAt 𝕜 (deriv f) ((k * z + l) / (m * z + n))) :
    HasDerivAt (deriv fun w ↦ f ((k * w + l) / (m * w + n)))
      (deriv (deriv f) ((k * z + l) / (m * z + n)) * ((k * n - l * m) / (m * z + n) ^ 2) ^ 2 +
        deriv f ((k * z + l) / (m * z + n)) * (-2 * m * (k * n - l * m) / (m * z + n) ^ 3)) z := by
  have hT := hasDerivAt_mul_add_div_mul_add (k := k) (l := l) hz
  have hT' := hasDerivAt_deriv_mul_add_div_mul_add (k := k) (l := l) hz
  -- The case `p = 1` of the second-order chain rule for `p · (f ∘ T)`.
  have h := hasDerivAt_deriv_mul_comp (p := fun _ ↦ (1 : 𝕜))
    (φ := fun w ↦ (k * w + l) / (m * w + n)) (F := f) (.of_forall fun _ ↦ differentiableAt_const _)
    ((((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne
      hz).mono fun w hw ↦ (hasDerivAt_mul_add_div_mul_add hw).differentiableAt)
    (hT.continuousAt.tendsto.eventually hf) (by simp) hT'.differentiableAt hf'
  simpa only [one_mul, deriv_const', deriv_const, zero_mul, mul_zero, zero_add, hT.deriv,
    hT'.deriv] using h

end TauCeti
