/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.Deriv

/-!
# The Euler equation: second-order Fuchsian equations with two singular points

The equation `w'' + (1 - ρ - ρ') w' / (z - c) + ρ ρ' w / (z - c)² = 0` has the singular points `c`
and `∞`, with exponents `ρ`, `ρ'` at `c` and `-ρ`, `-ρ'` at `∞`. On a preconnected open set on
which `z - c` lies in the slit plane, so that the principal powers and the principal logarithm of
`z - c` are holomorphic, its solutions are the combinations of `(z - c)^ρ` and `(z - c)^ρ'` when
`ρ ≠ ρ'`, and those of `(z - c)^ρ` and `(z - c)^ρ log (z - c)` when `ρ = ρ'`. In both cases the
two basis solutions have a Wronskian without zeros, so the span criterion for second-order
equations (`IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`) applies.

## Main results

* `IsOpen.eulerEquation_iff_of_ne`: the solutions for `ρ ≠ ρ'`.
* `IsOpen.eulerEquation_iff_of_eq`: the solutions for `ρ = ρ'`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §10.8, p. 208.
-/

public section

open Complex Filter Topology

namespace TauCeti

variable {U : Set ℂ} {c ρ ρ' : ℂ} {w : ℂ → ℂ}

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

/-- The span criterion for `w'' + a w' + b w = 0` on a preconnected open set, in the form used
here: two solutions whose Wronskian has no zero on `U` span all solutions on `U`. -/
private theorem exists_eq_mul_add_mul_of_solutions (hU : IsOpen U) (hUc : IsPreconnected U)
    {a b f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ U ∧ ∀ z ∈ U, deriv (deriv f₁) z + a z * deriv f₁ z +
      b z * f₁ z = 0)
    (hf₂ : DifferentiableOn ℂ f₂ U ∧ ∀ z ∈ U, deriv (deriv f₂) z + a z * deriv f₂ z +
      b z * f₂ z = 0)
    (hW : ∀ z ∈ U, f₁ z * deriv f₂ z - deriv f₁ z * f₂ z ≠ 0)
    (hw : DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + a z * deriv w z +
      b z * w z = 0) :
    ∃ K L, ∀ z ∈ U, w z = K * f₁ z + L * f₂ z := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  have hsol {v : ℂ → ℂ}
      (hv : ∀ z ∈ U, deriv (deriv v) z + a z * deriv v z + b z * v z = 0) :
      ∀ z ∈ U ∩ Set.univ, 1 * deriv (deriv v) z + a z * deriv v z + b z * v z = 0 :=
    fun z hz => by rw [one_mul]; exact hv z hz.1
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ (P := fun _ => 1)
    (fun _ _ => one_ne_zero) hf₁.1 hf₂.1 hw.1 (hsol hf₁.2) (hsol hf₂.2) (hsol hw.2) hz₀
    (hW z₀ hz₀)

end TauCeti

open TauCeti

variable {U : Set ℂ} {c ρ ρ' : ℂ} {w : ℂ → ℂ}

/-- **Two singular points, distinct exponents.** On a preconnected open set `U` on which `z - c`
lies in the slit plane, and for `ρ ≠ ρ'`, the solutions of
`w'' + (1 - ρ - ρ') w' / (z - c) + ρ ρ' w / (z - c)² = 0` are the functions
`K (z - c)^ρ + L (z - c)^ρ'`. -/
theorem IsOpen.eulerEquation_iff_of_ne (hU : IsOpen U) (hUc : IsPreconnected U)
    (hs : ∀ z ∈ U, z - c ∈ slitPlane) (hρ : ρ ≠ ρ') :
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - ρ - ρ') / (z - c) * deriv w z +
      ρ * ρ' / (z - c) ^ 2 * w z = 0) ↔
      ∃ K L, ∀ z ∈ U, w z = K * (z - c) ^ ρ + L * (z - c) ^ ρ' := by
  -- Every combination of the two powers is a solution.
  have hsol (K L : ℂ) {v : ℂ → ℂ} (h : ∀ z ∈ U, v z = K * (z - c) ^ ρ + L * (z - c) ^ ρ') :
      DifferentiableOn ℂ v U ∧ ∀ z ∈ U, deriv (deriv v) z + (1 - ρ - ρ') / (z - c) * deriv v z +
        ρ * ρ' / (z - c) ^ 2 * v z = 0 := by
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
  refine ⟨fun hw => ?_, fun ⟨K, L, h⟩ => hsol K L h⟩
  -- The Wronskian of the two powers is `(ρ' - ρ) (z - c)^ρ (z - c)^ρ' / (z - c)`.
  refine exists_eq_mul_add_mul_of_solutions hU hUc (hsol 1 0 (v := fun z => (z - c) ^ ρ)
    fun z _ => by ring) (hsol 0 1 (v := fun z => (z - c) ^ ρ') fun z _ => by ring)
    (fun z hz => ?_) hw
  have hz₀ := slitPlane_ne_zero (hs z hz)
  have hp (r : ℂ) : (z - c) ^ r ≠ 0 := by simp [cpow_eq_zero_iff, hz₀]
  rw [(hasDerivAt_sub_cpow (hs z hz) ρ).deriv, (hasDerivAt_sub_cpow (hs z hz) ρ').deriv,
    show (z - c) ^ ρ * (ρ' * (z - c) ^ ρ' / (z - c)) - ρ * (z - c) ^ ρ / (z - c) * (z - c) ^ ρ' =
      (ρ' - ρ) * (z - c) ^ ρ * (z - c) ^ ρ' / (z - c) by ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hρ.symm) (hp ρ)) (hp ρ')) hz₀

/-- **Two singular points, equal exponents.** On a preconnected open set `U` on which `z - c`
lies in the slit plane, the solutions of `w'' + (1 - 2ρ) w' / (z - c) + ρ² w / (z - c)² = 0` are the
functions `K (z - c)^ρ + L (z - c)^ρ log (z - c)`. -/
theorem IsOpen.eulerEquation_iff_of_eq (hU : IsOpen U) (hUc : IsPreconnected U)
    (hs : ∀ z ∈ U, z - c ∈ slitPlane) :
    (DifferentiableOn ℂ w U ∧ ∀ z ∈ U, deriv (deriv w) z + (1 - 2 * ρ) / (z - c) * deriv w z +
      ρ ^ 2 / (z - c) ^ 2 * w z = 0) ↔
      ∃ K L, ∀ z ∈ U, w z = K * (z - c) ^ ρ + L * ((z - c) ^ ρ * log (z - c)) := by
  rw [show 1 - 2 * ρ = 1 - ρ - ρ by ring, pow_two ρ]
  have hlog (z) (hz : z ∈ U) : HasDerivAt (fun z => log (z - c)) (1 / (z - c)) z :=
    HasDerivAt.clog ((hasDerivAt_id z).sub_const c) (hs z hz)
  -- Every combination of `(z - c)^ρ` and `(z - c)^ρ log (z - c)` is a solution.
  have hsol (K L : ℂ) {v : ℂ → ℂ}
      (h : ∀ z ∈ U, v z = K * (z - c) ^ ρ + L * ((z - c) ^ ρ * log (z - c))) :
      DifferentiableOn ℂ v U ∧ ∀ z ∈ U, deriv (deriv v) z + (1 - ρ - ρ) / (z - c) * deriv v z +
        ρ * ρ / (z - c) ^ 2 * v z = 0 := by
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
  refine ⟨fun hw => ?_, fun ⟨K, L, h⟩ => hsol K L h⟩
  -- The Wronskian of the two basis solutions is `(z - c)^ρ (z - c)^ρ / (z - c)`.
  refine exists_eq_mul_add_mul_of_solutions hU hUc (hsol 1 0 (v := fun z => (z - c) ^ ρ)
    fun z _ => by ring) (hsol 0 1 (v := fun z => (z - c) ^ ρ * log (z - c)) fun z _ => by ring)
    (fun z hz => ?_) hw
  have hz₀ := slitPlane_ne_zero (hs z hz)
  have hp : (z - c) ^ ρ ≠ 0 := by simp [cpow_eq_zero_iff, hz₀]
  rw [(hasDerivAt_sub_cpow (hs z hz) ρ).deriv,
    ((hasDerivAt_sub_cpow (hs z hz) ρ).fun_mul (hlog z hz)).deriv,
    show (z - c) ^ ρ * (ρ * (z - c) ^ ρ / (z - c) * log (z - c) + (z - c) ^ ρ * (1 / (z - c))) -
      ρ * (z - c) ^ ρ / (z - c) * ((z - c) ^ ρ * log (z - c)) =
        (z - c) ^ ρ * (z - c) ^ ρ / (z - c) by ring]
  exact div_ne_zero (mul_ne_zero hp hp) hz₀
