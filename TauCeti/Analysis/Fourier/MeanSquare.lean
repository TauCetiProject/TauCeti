/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mean squares of finite exponential sums

Separate the diagonal of the integrated square from the boundary terms. For distinct
frequencies the latter are two evaluations of the same off-diagonal Hilbert form, with
unit-modulus phases applied to the coefficients. This is the identity used in the proof of
Corollary 2 of Montgomery and Vaughan, *Hilbert's inequality* (1974).
-/

public section

open Complex Finset
open scoped ComplexConjugate

namespace TauCeti

/-- The diagonal of the integrated squared modulus of a finite exponential sum is
`(b - a) ∑ ‖cᵢ‖²`. The off-diagonal is the difference of the Hilbert forms at `b` and `a`,
with the coefficients given the phases `exp(i t λᵢ)`, divided by `i`. The integral is oriented. -/
theorem ofReal_intervalIntegral_norm_sum_mul_exp_sq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → ℂ) (ν : ι → ℝ) (hν : Set.InjOn ν s) (a b : ℝ) :
    let H (t : ℝ) := ∑ i ∈ s, ∑ j ∈ s.erase i,
      (c i * exp (↑(ν i) * t * I)) * conj (c j * exp (↑(ν j) * t * I)) /
        ((ν i : ℂ) - (ν j : ℂ))
    ((∫ t in a..b, ‖∑ i ∈ s, c i * exp (↑(ν i) * t * I)‖ ^ 2 : ℝ) : ℂ) =
      (↑b - ↑a) * (∑ i ∈ s, (‖c i‖ ^ 2 : ℝ) : ℂ) + (H b - H a) / I := by
  intro H
  let f (i j : ι) (t : ℝ) := c i * conj (c j) * exp (((ν i : ℂ) - ν j) * t * I)
  have hprod (i j : ι) (t : ℝ) :
      c i * exp (↑(ν i) * t * I) * conj (c j * exp (↑(ν j) * t * I)) = f i j t := by
    rw [map_mul, mul_mul_mul_comm, ← exp_conj, ← exp_add]
    simp only [f, map_mul, conj_ofReal, conj_I]
    congr 2
    ring
  have hsquare (t : ℝ) : ((‖∑ i ∈ s, c i * exp (↑(ν i) * t * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, f i j t := by
    rw [ofReal_pow, ← mul_conj', map_sum, sum_mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hprod i j t
  have hint (i j : ι) : IntervalIntegrable (f i j) MeasureTheory.volume a b :=
    (by unfold f; fun_prop : Continuous (f i j)).intervalIntegrable _ _
  have hintSum (i : ι) : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f i j t)
      MeasureTheory.volume a b := (by unfold f; fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hsquare]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hintSum i)]
  have hinner (i : ι) : (∫ t in a..b, ∑ j ∈ s, f i j t) =
      ∑ j ∈ s, ∫ t in a..b, f i j t := intervalIntegral.integral_finsetSum (fun j _ ↦ hint i j)
  refine (sum_congr rfl fun i _ ↦ hinner i).trans ?_
  simp_rw [H, ← sum_sub_distrib, sum_div, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← sum_erase_add _ _ hi, add_comm]
  congr 1
  · simp [f, intervalIntegral.integral_const, mul_conj']
  · refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_erase.mp hj
    have hne : (ν i : ℂ) - ν j ≠ 0 := sub_ne_zero.mpr fun h ↦
      hj'.1.symm (hν hi hj'.2 (ofReal_injective h))
    rw [hprod i j b, hprod i j a]
    dsimp only [f]
    have hexp (t : ℝ) : ((ν i : ℂ) - ν j) * t * I = (((ν i : ℂ) - ν j) * I) * t := by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (mul_ne_zero hne I_ne_zero)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end TauCeti
