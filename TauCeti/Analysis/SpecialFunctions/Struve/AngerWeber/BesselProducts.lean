/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Generating
import TauCeti.Analysis.SpecialFunctions.Bessel.J.ProductIntegral
import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.IntegerOrder
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Anger, Weber and Struve functions as series of products of Bessel functions

For every complex `ν` and `z ≠ 0`, with `∑'` for a sum whose term with `k = 0` is halved,

* `𝐉_ν(z) = 2 sin(νπ/2) S(z) + 2 cos(νπ/2) C(z)`, `𝐄_ν(z) = 2 sin(νπ/2) C(z) - 2 cos(νπ/2) S(z)`,
* `S(z) = ∑_{k ≥ 0} (-1)ᵏ J_{k+1/2-ν/2}(z/2) J_{k+1/2+ν/2}(z/2)`,
* `C(z) = ∑'_{k ≥ 0} (-1)ᵏ J_{k-ν/2}(z/2) J_{k+ν/2}(z/2)`

(DLMF 11.10.30–11.10.31). At `ν = 0` and `ν = 1` this gives series of products for the Struve
functions `𝐇₀` and `𝐇₁` (DLMF 11.4.21 and 11.4.22).

## Main results

* `Complex.hasSum_angerJ_besselJ_mul_besselJ`, `Complex.hasSum_weberE_besselJ_mul_besselJ`: the
  expansions of `𝐉_ν(z)` and `𝐄_ν(z)`.
* `Complex.hasSum_struveH_zero_left_besselJ_sq`: `𝐇₀(z) = 2 ∑_{k ≥ 0} (-1)ᵏ J_{k+1/2}(z/2)²`.
* `Complex.hasSum_struveH_one_left_besselJ_mul_besselJ`:
  `𝐇₁(z) = 4 ∑_{k ≥ 0} J_{2k+1/2}(z/2) J_{2k+3/2}(z/2)`.

## Proof

Folding the defining integrals about `θ = π/2` expresses `𝐉_ν(z)` and `𝐄_ν(z)` through the integrals
of `sin(z cos θ) cos(νθ)` and `cos(z cos θ) cos(νθ)` over `[0, π/2]`. The Jacobi–Anger series expand
`sin(z cos θ)` and `cos(z cos θ)` in Bessel functions of integer order, and
`Complex.hasSum_mul_besselJ_mul_besselJ` turns the terms into products. For `𝐇₁` the series
`1 = J₀(w) + 2 ∑_{k ≥ 1} J_{2k}(w)` is used as well; it accounts for the constant in
`𝐄₁ = 2/π - 𝐇₁` and removes every second term.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/11.4> and
  <https://dlmf.nist.gov/11.10>.

The expansions of `𝐉_ν` and `𝐄_ν` follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Struve/AngerWeber/LommelConnections.lean`
(`angerJ_bessel_products`, `weberE_bessel_products`), stated there for `z` in the slit plane.
-/

public section

open MeasureTheory Set
open scoped Nat Real

namespace Complex

/-! ### The Anger and Weber integrals folded about `π / 2` -/

private theorem integral_angerWeber_phase (G : ℂ → ℂ) (ν z : ℂ)
    (hf : IntervalIntegrable (fun θ : ℝ ↦ G (ν * θ - z * Real.sin θ)) volume 0 π) :
    ∫ θ in (0 : ℝ)..π, G (ν * θ - z * Real.sin θ) =
      ∫ ψ in (0 : ℝ)..π / 2, (G ((ν * π / 2 - z * Real.cos ψ) + ν * ψ) +
        G ((ν * π / 2 - z * Real.cos ψ) - ν * ψ)) := by
  rw [intervalIntegral.integral_eq_integral_add_sub_midpoint hf, zero_add, sub_zero]
  refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
  rw [add_comm (π / 2) ψ, Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub]
  have h₁ : ν * ((ψ + π / 2 : ℝ) : ℂ) - z * Real.cos ψ =
      (ν * π / 2 - z * Real.cos ψ) + ν * ψ := by push_cast; ring
  have h₂ : ν * ((π / 2 - ψ : ℝ) : ℂ) - z * Real.cos ψ =
      (ν * π / 2 - z * Real.cos ψ) - ν * ψ := by push_cast; ring
  rw [h₁, h₂]

private theorem intervalIntegrable_mul_cos {G : ℂ → ℂ} (hG : Continuous G) (ν z : ℂ) :
    IntervalIntegrable (fun θ : ℝ ↦ G (z * Real.cos θ) * cos (ν * θ)) volume 0 (π / 2) :=
  (by fun_prop : Continuous _).intervalIntegrable _ _

private theorem angerJ_eq_integral_add (ν z : ℂ) :
    angerJ ν z = sin (ν * π / 2) *
        (2 / π * ∫ θ in (0 : ℝ)..π / 2, sin (z * Real.cos θ) * cos (ν * θ)) +
      cos (ν * π / 2) * (2 / π * ∫ θ in (0 : ℝ)..π / 2, cos (z * Real.cos θ) * cos (ν * θ)) := by
  have h (ψ : ℝ) : cos ((ν * π / 2 - z * Real.cos ψ) + ν * ψ) +
      cos ((ν * π / 2 - z * Real.cos ψ) - ν * ψ) =
      2 * sin (ν * π / 2) * (sin (z * Real.cos ψ) * cos (ν * ψ)) +
        2 * cos (ν * π / 2) * (cos (z * Real.cos ψ) * cos (ν * ψ)) := by
    simp only [cos_add, cos_sub, sin_sub]
    ring
  rw [angerJ_def, integral_angerWeber_phase cos ν z
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [h]
  rw [intervalIntegral.integral_add ((intervalIntegrable_mul_cos continuous_sin ν z).const_mul _)
      ((intervalIntegrable_mul_cos continuous_cos ν z).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private theorem weberE_eq_integral_sub (ν z : ℂ) :
    weberE ν z = sin (ν * π / 2) *
        (2 / π * ∫ θ in (0 : ℝ)..π / 2, cos (z * Real.cos θ) * cos (ν * θ)) -
      cos (ν * π / 2) * (2 / π * ∫ θ in (0 : ℝ)..π / 2, sin (z * Real.cos θ) * cos (ν * θ)) := by
  have h (ψ : ℝ) : sin ((ν * π / 2 - z * Real.cos ψ) + ν * ψ) +
      sin ((ν * π / 2 - z * Real.cos ψ) - ν * ψ) =
      2 * sin (ν * π / 2) * (cos (z * Real.cos ψ) * cos (ν * ψ)) -
        2 * cos (ν * π / 2) * (sin (z * Real.cos ψ) * cos (ν * ψ)) := by
    simp only [sin_add, sin_sub, cos_sub]
    ring
  rw [weberE_def, integral_angerWeber_phase sin ν z
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [h]
  rw [intervalIntegral.integral_sub ((intervalIntegrable_mul_cos continuous_cos ν z).const_mul _)
      ((intervalIntegrable_mul_cos continuous_sin ν z).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-! ### Series of products with orders `k ± ν / 2` and `k + 1 / 2 ± ν / 2` -/

private theorem hasSum_products_odd (ν z : ℂ) :
    HasSum (fun k : ℕ ↦ 2 * (-1) ^ k *
        (besselJ (k + 1 / 2 - ν / 2) (z / 2) * besselJ (k + 1 / 2 + ν / 2) (z / 2)))
      (2 / π * ∫ θ in (0 : ℝ)..π / 2, sin (z * Real.cos θ) * cos (ν * θ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- The orders of the two factors do not both vanish, since their sum is `2 k + 1`.
    have h (k : ℕ) :
        besselJ (k + 1 / 2 - ν / 2) (0 / 2) * besselJ (k + 1 / 2 + ν / 2) (0 / 2) = 0 := by
      rw [zero_div, besselJ_zero, besselJ_zero]
      split_ifs with h₁ h₂ <;> simp only [mul_zero, mul_one]
      refine (Nat.cast_add_one_ne_zero (R := ℂ) (2 * k) ?_).elim
      push_cast
      linear_combination h₁ + h₂
    simp only [h, zero_mul, sin_zero, mul_zero, intervalIntegral.integral_zero]
    exact hasSum_zero
  have h (w : ℂ) : HasSum (fun k : ℕ ↦ 2 * (-1) ^ k * besselJ (2 * k + 1 : ℕ) w) (sin w) := by
    simpa [mul_assoc] using hasSum_neg_one_pow_mul_besselJ_odd w
  have hs := hasSum_mul_besselJ_mul_besselJ (c := fun k ↦ 2 * (-1) ^ k) (n := fun k ↦ 2 * k + 1)
    (div_ne_zero hz two_ne_zero)
    (Function.Injective.summable_norm_mul_pow_div_factorial (C := 2) (fun a b h ↦ by simpa using h)
      (by simp) _) ν
  simp only [mul_div_cancel₀ z two_ne_zero, (h _).tsum_eq] at hs
  refine hs.congr_fun fun k ↦ ?_
  have e₁ : (((2 * k + 1 : ℕ) : ℂ) - ν) / 2 = k + 1 / 2 - ν / 2 := by push_cast; ring
  have e₂ : (((2 * k + 1 : ℕ) : ℂ) + ν) / 2 = k + 1 / 2 + ν / 2 := by push_cast; ring
  rw [e₁, e₂]

/-- The series over the even orders, with the sign `εᵏ` for `ε = ± 1`. -/
private theorem hasSum_products_even (ε : ℤˣ) {g : ℂ → ℂ}
    (hg : ∀ w, HasSum (fun k : ℕ ↦ 2 * ((ε : ℂ) ^ (k + 1) * besselJ (2 * k + 2) w))
      (g w - besselJ 0 w)) (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦ (if k = 0 then 1 else 2) * (ε : ℂ) ^ k *
        (besselJ (k - ν / 2) (z / 2) * besselJ (k + ν / 2) (z / 2)))
      (2 / π * ∫ θ in (0 : ℝ)..π / 2, g (z * Real.cos θ) * cos (ν * θ)) := by
  have hε (k : ℕ) : ‖(ε : ℂ) ^ k‖ = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have h (w : ℂ) : HasSum (fun k : ℕ ↦ (if k = 0 then 1 else 2) * (ε : ℂ) ^ k *
      besselJ (2 * k : ℕ) w) (g w) := by
    simpa only [mul_assoc] using (TauCeti.hasSum_ite_zero_one_two_mul_iff
      (f := fun k ↦ (ε : ℂ) ^ k * besselJ (2 * k : ℕ) w)).2 (by simpa [mul_add] using hg w)
  have hs := hasSum_mul_besselJ_mul_besselJ (c := fun k ↦ (if k = 0 then 1 else 2) * (ε : ℂ) ^ k)
    (n := fun k ↦ 2 * k) (div_ne_zero hz two_ne_zero)
    (Function.Injective.summable_norm_mul_pow_div_factorial (C := 2) (fun a b h ↦ by simpa using h)
      (fun k ↦ by rw [norm_mul, hε]; split_ifs <;> simp) _) ν
  simp only [mul_div_cancel₀ z two_ne_zero, (h _).tsum_eq] at hs
  refine hs.congr_fun fun k ↦ ?_
  have e₁ : (((2 * k : ℕ) : ℂ) - ν) / 2 = k - ν / 2 := by push_cast; ring
  have e₂ : (((2 * k : ℕ) : ℂ) + ν) / 2 = k + ν / 2 := by push_cast; ring
  rw [e₁, e₂]

private theorem hasSum_products_cos (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦ (if k = 0 then 1 else 2) * (-1) ^ k *
        (besselJ (k - ν / 2) (z / 2) * besselJ (k + ν / 2) (z / 2)))
      (2 / π * ∫ θ in (0 : ℝ)..π / 2, cos (z * Real.cos θ) * cos (ν * θ)) := by
  simpa using hasSum_products_even (-1) (g := cos)
    (fun w ↦ by simpa using hasSum_neg_one_pow_mul_besselJ_even w) ν hz

/-- The expansion of the Anger function in products of Bessel functions (DLMF 11.10.30): for every
complex `ν` and `z ≠ 0`, with principal powers in the Bessel functions, `𝐉_ν(z)` is the sum of
`2 sin(νπ/2) ∑_{k ≥ 0} (-1)ᵏ J_{k+1/2-ν/2}(z/2) J_{k+1/2+ν/2}(z/2)` and
`2 cos(νπ/2) ∑'_{k ≥ 0} (-1)ᵏ J_{k-ν/2}(z/2) J_{k+ν/2}(z/2)`, where the prime means that the term
with `k = 0` is halved. -/
theorem hasSum_angerJ_besselJ_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦
      sin (ν * π / 2) * (2 * (-1) ^ k *
        (besselJ (k + 1 / 2 - ν / 2) (z / 2) * besselJ (k + 1 / 2 + ν / 2) (z / 2))) +
      cos (ν * π / 2) * ((if k = 0 then 1 else 2) * (-1) ^ k *
        (besselJ (k - ν / 2) (z / 2) * besselJ (k + ν / 2) (z / 2))))
      (angerJ ν z) := by
  rw [angerJ_eq_integral_add]
  exact ((hasSum_products_odd ν z).mul_left _).add ((hasSum_products_cos ν hz).mul_left _)

/-- The expansion of the Weber function in products of Bessel functions (DLMF 11.10.31): for every
complex `ν` and `z ≠ 0`, with principal powers in the Bessel functions, `𝐄_ν(z)` is the difference
of `2 sin(νπ/2) ∑'_{k ≥ 0} (-1)ᵏ J_{k-ν/2}(z/2) J_{k+ν/2}(z/2)`, where the prime means that the term
with `k = 0` is halved, and
`2 cos(νπ/2) ∑_{k ≥ 0} (-1)ᵏ J_{k+1/2-ν/2}(z/2) J_{k+1/2+ν/2}(z/2)`. -/
theorem hasSum_weberE_besselJ_mul_besselJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦
      sin (ν * π / 2) * ((if k = 0 then 1 else 2) * (-1) ^ k *
        (besselJ (k - ν / 2) (z / 2) * besselJ (k + ν / 2) (z / 2))) -
      cos (ν * π / 2) * (2 * (-1) ^ k *
        (besselJ (k + 1 / 2 - ν / 2) (z / 2) * besselJ (k + 1 / 2 + ν / 2) (z / 2))))
      (weberE ν z) := by
  rw [weberE_eq_integral_sub]
  exact ((hasSum_products_cos ν hz).mul_left _).sub ((hasSum_products_odd ν z).mul_left _)

/-! ### Struve functions of orders zero and one -/

/-- The Struve function of order zero as a series of squares of Bessel functions (DLMF 11.4.21):
`𝐇₀(z) = 2 ∑_{k ≥ 0} (-1)ᵏ J_{k+1/2}(z/2)²` for every complex `z`. -/
theorem hasSum_struveH_zero_left_besselJ_sq (z : ℂ) :
    HasSum (fun k : ℕ ↦ 2 * (-1) ^ k * besselJ (k + 1 / 2) (z / 2) ^ 2) (struveH 0 z) := by
  have h : struveH 0 z =
      2 / π * ∫ θ in (0 : ℝ)..π / 2, sin (z * Real.cos θ) * cos (0 * θ) := by
    rw [← neg_neg (struveH 0 z), ← weberE_zero_left, weberE_eq_integral_sub]
    simp
  rw [h]
  simpa [sq] using hasSum_products_odd 0 z

/-- The Struve function of order one as a series of products of Bessel functions (DLMF 11.4.22):
`𝐇₁(z) = 4 ∑_{k ≥ 0} J_{2k+1/2}(z/2) J_{2k+3/2}(z/2)` for every complex `z`. -/
theorem hasSum_struveH_one_left_besselJ_mul_besselJ (z : ℂ) :
    HasSum (fun k : ℕ ↦ 4 * (besselJ (2 * k + 1 / 2) (z / 2) * besselJ (2 * k + 3 / 2) (z / 2)))
      (struveH 1 z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h (k : ℕ) : besselJ (2 * k + 1 / 2) (0 / 2) = 0 := by
      rw [zero_div, besselJ_zero, ite_eq_right]
      simpa using ofReal_ne_zero.2 (by positivity : (2 * k + 1 / 2 : ℝ) ≠ 0)
    simp only [h, struveH_zero_right (ν := 1) (by norm_num)]
    simp
  -- Subtract the series of `𝐄₁ = 2/π - 𝐇₁` from the series without signs, whose sum is `2/π`.
  have h₁ := hasSum_weberE_besselJ_mul_besselJ 1 hz
  have h₂ := hasSum_products_even 1 (g := fun _ ↦ 1)
    (fun w ↦ by simpa using hasSum_besselJ_even w) 1 hz
  have hint : ∫ θ in (0 : ℝ)..π / 2, 1 * cos (1 * θ) = 1 := by
    simp only [one_mul]
    rw [← intervalIntegral.integral_congr fun θ _ ↦ ofReal_cos θ, intervalIntegral.integral_ofReal]
    simp
  have h := h₂.sub h₁
  rw [hint, mul_one, weberE_one_left, sub_sub_cancel] at h
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k + 1 := fun a b h ↦ by simpa using h
  refine ((hinj.hasSum_iff fun k hk ↦ ?_).2 h).congr_fun fun k ↦ ?_
  · have hk' : Even k := Nat.not_odd_iff_even.1 fun ⟨j, hj⟩ ↦ hk ⟨j, hj.symm⟩
    simp [hk'.neg_one_pow]
  · have e₁ : ((2 * k + 1 : ℕ) : ℂ) - 1 / 2 = 2 * k + 1 / 2 := by push_cast; ring
    have e₂ : ((2 * k + 1 : ℕ) : ℂ) + 1 / 2 = 2 * k + 3 / 2 := by push_cast; ring
    rw [Function.comp_apply, e₁, e₂, (odd_two_mul_add_one k).neg_one_pow, one_mul,
      sin_pi_div_two, cos_pi_div_two, ite_eq_right (Nat.succ_ne_zero _)]
    simp only [Units.val_one, Int.cast_one, one_pow]
    ring

end Complex
