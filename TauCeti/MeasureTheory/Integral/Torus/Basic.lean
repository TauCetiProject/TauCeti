/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

/-! # Finite operations and monomials under torus integration

Torus integration commutes with finite sums of integrable functions and with multiplying
a scalar integrand by a constant vector. These operations allow polynomial expansions to
be integrated term by term. Products in separate coordinates factor into circle integrals;
the resulting centered Laurent and coordinate monomial orthogonality formulas extract
multivariate Cauchy coefficients for radii of either sign. If any radius is zero, the
integral vanishes for every integrand.
-/

public section

open Complex MeasureTheory
open scoped Real

namespace TauCeti

variable {n : ℕ}

section VectorValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One zero radius makes the torus integral vanish, regardless of the other radii. -/
theorem torusIntegral_eq_zero_of_radius_eq_zero {R : Fin n → ℝ} {i : Fin n} (hi : R i = 0)
    (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) :
    (∯ z in T(c, R), f z) = 0 := by
  have h (θ : Fin n → ℝ) : (∏ j, (R j : ℂ) * exp (θ j * I) * I) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [torusIntegral, h, zero_smul, integral_zero]

/-- A finite sum of torus-integrable functions can be integrated term by term. -/
theorem torusIntegral_finsetSum {ι : Type*} {s : Finset ι}
    {f : ι → (Fin n → ℂ) → E} {c : Fin n → ℂ} {R : Fin n → ℝ}
    (hf : ∀ i ∈ s, TorusIntegrable (f i) c R) :
    (∯ z in T(c, R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∯ z in T(c, R), f i z := by
  simp only [torusIntegral, Finset.smul_sum]
  exact integral_finsetSum s fun i hi => (hf i hi).function_integrable

/-- A constant vector factors out of a scalar torus integral. -/
@[simp]
theorem torusIntegral_smul_const [CompleteSpace E] (f : (Fin n → ℂ) → ℂ) (v : E)
    (c : Fin n → ℂ) (R : Fin n → ℝ) :
    (∯ z in T(c, R), f z • v) = (∯ z in T(c, R), f z) • v := by
  simp only [torusIntegral, smul_smul, smul_eq_mul, integral_smul_const]

end VectorValued

/-- A product in separate coordinates integrates as the product of the circle integrals.
No integrability hypothesis is required. -/
theorem torusIntegral_prod (f : Fin n → ℂ → ℂ)
    (c : Fin n → ℂ) (R : Fin n → ℝ) :
    (∯ z in T(c, R), ∏ i, f i (z i)) = ∏ i, ∮ z in C(c i, R i), f i z := by
  simp only [torusIntegral, smul_eq_mul, ← Finset.prod_mul_distrib, torusMap,
    volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod
    (fun i (θ : ℝ) => (R i * Complex.exp (θ * I) * I : ℂ) *
      f i (c i + R i * Complex.exp (θ * I)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [circleIntegral_def_Icc]
  simp [deriv_circleMap, circleMap]

/-- Orthogonality of centered Laurent monomials over a torus with nonzero radii. -/
theorem torusIntegral_prod_sub_zpow (c : Fin n → ℂ) {R : Fin n → ℝ} (hR : ∀ i, R i ≠ 0)
    (k : Fin n → ℤ) :
    (∯ z in T(c, R), ∏ i, (z i - c i) ^ k i) =
      if ∀ i, k i = -1 then (2 * π * I) ^ n else 0 := by
  rw [torusIntegral_prod (fun i z => (z - c i) ^ k i)]
  split_ifs with hk
  · simp [hk, hR]
  · obtain ⟨i, hi⟩ := not_forall.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (circleIntegral.integral_sub_zpow_of_ne hi _ _ _)

/-- Orthogonality of coordinate monomials against the multivariate Cauchy kernel on a torus
with nonzero radii. -/
theorem torusIntegral_prod_pow_div_pow (a b : Fin n → ℕ)
    {R : Fin n → ℝ} (hR : ∀ i, R i ≠ 0) :
    (∯ z in T(0, R), ∏ i, z i ^ b i / z i ^ (a i + 1)) =
      if b = a then (2 * π * I) ^ n else 0 := by
  have heq : (∯ z in T(0, R), ∏ i, z i ^ b i / z i ^ (a i + 1)) =
      ∯ z in T(0, R), ∏ i, (z i - (0 : Fin n → ℂ) i) ^ ((b i : ℤ) - (a i + 1)) := by
    simp only [torusIntegral]
    congr 1; funext θ; congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hz : torusMap 0 R θ i ≠ 0 := by simp [torusMap, hR i, exp_ne_zero]
    rw [Pi.zero_apply, sub_zero, ← Nat.cast_add_one, zpow_natCast_sub_natCast₀ hz]
  rw [heq, torusIntegral_prod_sub_zpow 0 hR]
  have hiff : (∀ i, (b i : ℤ) - (a i + 1) = -1) ↔ b = a := by
    rw [funext_iff]
    exact forall_congr' fun i => by omega
  simp [hiff]

end TauCeti
