/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Euler equation: second-order Fuchsian equations with two singular points

The equation `w'' + (1 - ρ - ρ') w' / (z - c) + ρ ρ' w / (z - c)² = 0` has the singular points `c`
and `∞`, with exponents `ρ`, `ρ'` at `c` and `-ρ`, `-ρ'` at `∞`. On a preconnected open set on
which `z - c` lies in the slit plane, so that the principal powers and the principal logarithm of
`z - c` are holomorphic, its solutions are the combinations of `(z - c)^ρ` and `(z - c)^ρ'` when
`ρ ≠ ρ'`, and those of `(z - c)^ρ` and `(z - c)^ρ log (z - c)` when `ρ = ρ'`.

## Main results

* `TauCeti.eulerEquation_iff_of_ne`: the solutions for `ρ ≠ ρ'`.
* `TauCeti.eulerEquation_iff_of_eq`: the solutions for `ρ = ρ'`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §10.8, p. 208.
-/

public section

open Complex Filter Topology

namespace TauCeti

variable {U : Set ℂ} {c ρ ρ' z : ℂ} {w : ℂ → ℂ}

/-- The derivative of `(z - c)^ρ`, written with the same power. -/
private theorem hasDerivAt_sub_cpow (hz : z - c ∈ slitPlane) (ρ : ℂ) :
    HasDerivAt (fun z => (z - c) ^ ρ) (ρ * (z - c) ^ ρ / (z - c)) z := by
  have h := ((hasDerivAt_id z).sub_const c).cpow_const (c := ρ) hz
  refine h.congr_deriv ?_
  rw [id_eq, cpow_sub _ _ (slitPlane_ne_zero hz), cpow_one, mul_one, mul_div_assoc]

/-- The second derivative of `(z - c)^ρ`, written with the same power. -/
private theorem hasDerivAt_mul_sub_cpow_div (hz : z - c ∈ slitPlane) (ρ : ℂ) :
    HasDerivAt (fun z => ρ * (z - c) ^ ρ / (z - c)) (ρ * (ρ - 1) * (z - c) ^ ρ / (z - c) ^ 2)
      z := by
  have hz₀ := slitPlane_ne_zero hz
  refine (((hasDerivAt_sub_cpow hz ρ).const_mul ρ).div ((hasDerivAt_id z).sub_const c)
    hz₀).congr_deriv ?_
  simp only [id_eq]
  field_simp

/-- A solution of the Euler equation satisfies a first-order equation: `(z - c) w' - ρ' w` is a
constant multiple of `(z - c)^ρ`. -/
private theorem exists_sub_mul_deriv_sub_mul_eq (hU : IsOpen U) (hUc : IsPreconnected U)
    (hs : ∀ z ∈ U, z - c ∈ slitPlane) (hw : DifferentiableOn ℂ w U)
    (h : ∀ z ∈ U, deriv (deriv w) z + (1 - ρ - ρ') / (z - c) * deriv w z +
      ρ * ρ' / (z - c) ^ 2 * w z = 0) :
    ∃ K, ∀ z ∈ U, (z - c) * deriv w z - ρ' * w z = K * (z - c) ^ ρ := by
  have hG (z) (hz : z ∈ U) : HasDerivAt
      (fun z => (z - c) ^ (-ρ) * ((z - c) * deriv w z - ρ' * w z)) 0 z := by
    have h₁ := (hw.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have h₂ := ((hw.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hz₀ := slitPlane_ne_zero (hs z hz)
    refine ((hasDerivAt_sub_cpow (hs z hz) (-ρ)).mul
      ((((hasDerivAt_id z).sub_const c).mul h₂).sub (h₁.const_mul ρ'))).congr_deriv ?_
    have := h z hz
    field_simp at this
    simp only [id_eq, Pi.mul_apply, Pi.sub_apply]
    field_simp
    linear_combination (z - c) ^ (-ρ) * this
  obtain ⟨K, hK⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz => (hG z hz).differentiableAt.differentiableWithinAt) fun z hz => (hG z hz).deriv
  refine ⟨K, fun z hz => ?_⟩
  have hp : (z - c) ^ ρ ≠ 0 := by simp [cpow_eq_zero_iff, slitPlane_ne_zero (hs z hz)]
  rw [← hK z hz, cpow_neg]
  field_simp

/-- A function with first and second derivatives of the given form solves the equation. -/
private theorem eulerEquation_of_hasDerivAt (hU : IsOpen U) {w₁ w₂ : ℂ → ℂ}
    (h₁ : ∀ z ∈ U, HasDerivAt w (w₁ z) z) (h₂ : ∀ z ∈ U, HasDerivAt w₁ (w₂ z) z)
    (h : ∀ z ∈ U, w₂ z + (1 - ρ - ρ') / (z - c) * w₁ z + ρ * ρ' / (z - c) ^ 2 * w z = 0) :
    DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - ρ - ρ') / (z - c) * deriv w z +
      ρ * ρ' / (z - c) ^ 2 * w z = 0 := by
  refine ⟨fun z hz => (h₁ z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have he : deriv w =ᶠ[𝓝 z] w₁ := by
    filter_upwards [hU.mem_nhds hz] with x hx using (h₁ x hx).deriv
  rw [he.deriv_eq, (h₂ z hz).deriv, he.eq_of_nhds, h z hz]

/-- **Two singular points, distinct exponents.** On a preconnected open set `U` on which `z - c`
lies in the slit plane, and for `ρ ≠ ρ'`, the solutions of
`w'' + (1 - ρ - ρ') w' / (z - c) + ρ ρ' w / (z - c)² = 0` are the functions
`K (z - c)^ρ + L (z - c)^ρ'`. -/
theorem eulerEquation_iff_of_ne (hU : IsOpen U) (hUc : IsPreconnected U)
    (hs : ∀ z ∈ U, z - c ∈ slitPlane) (hρ : ρ ≠ ρ') :
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - ρ - ρ') / (z - c) * deriv w z +
      ρ * ρ' / (z - c) ^ 2 * w z = 0) ↔
      ∃ K L, ∀ z ∈ U, w z = K * (z - c) ^ ρ + L * (z - c) ^ ρ' := by
  constructor
  · rintro ⟨hw, h⟩
    obtain ⟨K, hK⟩ := exists_sub_mul_deriv_sub_mul_eq hU hUc hs hw h
    obtain ⟨L, hL⟩ := exists_sub_mul_deriv_sub_mul_eq (ρ := ρ') (ρ' := ρ) hU hUc hs hw
      fun z hz => by linear_combination h z hz
    refine ⟨K / (ρ - ρ'), -L / (ρ - ρ'), fun z hz => ?_⟩
    have hd : ρ - ρ' ≠ 0 := sub_ne_zero.2 hρ
    field_simp
    linear_combination hK z hz - hL z hz
  · rintro ⟨K, L, h⟩
    refine eulerEquation_of_hasDerivAt hU
      (w₁ := fun z => K * (ρ * (z - c) ^ ρ / (z - c)) + L * (ρ' * (z - c) ^ ρ' / (z - c)))
      (w₂ := fun z => K * (ρ * (ρ - 1) * (z - c) ^ ρ / (z - c) ^ 2) +
        L * (ρ' * (ρ' - 1) * (z - c) ^ ρ' / (z - c) ^ 2)) (fun z hz => ?_) (fun z hz => ?_)
      fun z hz => ?_
    · refine HasDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem (hU.mem_nhds hz) h)
      exact ((hasDerivAt_sub_cpow (hs z hz) ρ).const_mul K).add
        ((hasDerivAt_sub_cpow (hs z hz) ρ').const_mul L)
    · exact ((hasDerivAt_mul_sub_cpow_div (hs z hz) ρ).const_mul K).add
        ((hasDerivAt_mul_sub_cpow_div (hs z hz) ρ').const_mul L)
    · have hz₀ := slitPlane_ne_zero (hs z hz)
      simp only [h z hz]
      field_simp
      ring

/-- **Two singular points, equal exponents.** On a preconnected open set `U` on which `z - c`
lies in the slit plane, the solutions of `w'' + (1 - 2ρ) w' / (z - c) + ρ² w / (z - c)² = 0` are the
functions `K (z - c)^ρ + L (z - c)^ρ log (z - c)`. -/
theorem eulerEquation_iff_of_eq (hU : IsOpen U) (hUc : IsPreconnected U)
    (hs : ∀ z ∈ U, z - c ∈ slitPlane) :
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - 2 * ρ) / (z - c) * deriv w z +
      ρ ^ 2 / (z - c) ^ 2 * w z = 0) ↔
      ∃ K L, ∀ z ∈ U, w z = K * (z - c) ^ ρ + L * ((z - c) ^ ρ * log (z - c)) := by
  rw [show 1 - 2 * ρ = 1 - ρ - ρ by ring, pow_two ρ]
  have hlog (z) (hz : z ∈ U) : HasDerivAt (fun z => log (z - c)) (1 / (z - c)) z :=
    HasDerivAt.clog ((hasDerivAt_id z).sub_const c) (hs z hz)
  constructor
  · rintro ⟨hw, h⟩
    obtain ⟨L, hL⟩ := exists_sub_mul_deriv_sub_mul_eq hU hUc hs hw h
    have hp (z) (hz : z ∈ U) : (z - c) ^ ρ ≠ 0 := by
      simp [cpow_eq_zero_iff, slitPlane_ne_zero (hs z hz)]
    -- Hence `(z - c)^(-ρ) w - L log (z - c)` is constant.
    have hG (z) (hz : z ∈ U) :
        HasDerivAt (fun z => (z - c) ^ (-ρ) * w z - L * log (z - c)) 0 z := by
      have hz₀ := slitPlane_ne_zero (hs z hz)
      refine (((hasDerivAt_sub_cpow (hs z hz) (-ρ)).mul
        (hw.differentiableAt (hU.mem_nhds hz)).hasDerivAt).sub
          ((hlog z hz).const_mul L)).congr_deriv ?_
      have := hp z hz
      rw [cpow_neg]
      field_simp
      linear_combination hL z hz
    obtain ⟨K, hK⟩ := hU.exists_is_const_of_deriv_eq_zero hUc
      (fun z hz => (hG z hz).differentiableAt.differentiableWithinAt) fun z hz => (hG z hz).deriv
    refine ⟨K, L, fun z hz => ?_⟩
    have := hp z hz
    rw [← hK z hz, cpow_neg]
    field_simp
    ring
  · rintro ⟨K, L, h⟩
    refine eulerEquation_of_hasDerivAt hU
      (w₁ := fun z => K * (ρ * (z - c) ^ ρ / (z - c)) +
        L * (ρ * (z - c) ^ ρ / (z - c) * log (z - c) + (z - c) ^ ρ * (1 / (z - c))))
      (w₂ := fun z => K * (ρ * (ρ - 1) * (z - c) ^ ρ / (z - c) ^ 2) +
        L * (ρ * (ρ - 1) * (z - c) ^ ρ / (z - c) ^ 2 * log (z - c) +
          (2 * ρ - 1) * (z - c) ^ ρ / (z - c) ^ 2)) (fun z hz => ?_) (fun z hz => ?_)
      fun z hz => ?_
    · refine HasDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem (hU.mem_nhds hz) h)
      exact ((hasDerivAt_sub_cpow (hs z hz) ρ).const_mul K).add
        (((hasDerivAt_sub_cpow (hs z hz) ρ).mul (hlog z hz)).const_mul L)
    · have hz₀ := slitPlane_ne_zero (hs z hz)
      have hi : HasDerivAt (fun z => 1 / (z - c)) (-1 / (z - c) ^ 2) z := by
        simpa using ((hasDerivAt_id z).sub_const c).fun_inv hz₀
      refine (((hasDerivAt_mul_sub_cpow_div (hs z hz) ρ).const_mul K).add
        ((((hasDerivAt_mul_sub_cpow_div (hs z hz) ρ).mul (hlog z hz)).add
          ((hasDerivAt_sub_cpow (hs z hz) ρ).mul hi)).const_mul L)).congr_deriv ?_
      field_simp
      ring
    · have hz₀ := slitPlane_ne_zero (hs z hz)
      simp only [h z hz]
      field_simp
      ring

end TauCeti
