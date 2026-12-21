/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Euclidean Poisson kernel for Carleson measures

This file introduces the normalized Euclidean Poisson kernel `P_t` on `ℝⁿ`, with its closed-form
normalizing constant, positivity, dilation scaling, integrability, and unit total mass, as used in
Carleson's `L^p` Poisson test.

## Main declarations

* `TauCeti.Carleson.poissonConst`: the normalizing constant `c_n`, with closed form
  `TauCeti.Carleson.poissonConst_eq`: `c_n = Γ((n + 1) / 2) / π ^ ((n + 1) / 2)`.
* `TauCeti.Carleson.poissonKernel`: `P_t(x) = c_n t (t² + ‖x‖²)^{-(n+1)/2}`.
* `TauCeti.Carleson.poissonKernel_smul`: dilation scaling `P_t(t • x) = t ^ (-n) * P_1(x)`.
* `TauCeti.Carleson.integrable_poissonKernel`: `P_t` is integrable for every `t`.
* `TauCeti.Carleson.integral_poissonKernel`: unit mass `∫ x, P_t(x) = 1` for every `t > 0`.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

namespace TauCeti.Carleson

open MeasureTheory Module

section PoissonKernel

variable {n : ℕ}

/-- The normalization constant `c_n` of the `n`-dimensional Euclidean Poisson kernel, chosen so
that `∫ x, poissonKernel t x = 1` for all `t > 0`. -/
noncomputable def poissonConst (n : ℕ) : ℝ :=
  (∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2))⁻¹

/-- Unfolding lemma for `TauCeti.Carleson.poissonConst`. -/
theorem poissonConst_def (n : ℕ) :
    poissonConst n = (∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2))⁻¹ :=
  (rfl)

/-- Closed form of the Poisson constant: `c_n = Γ((n + 1) / 2) / π ^ ((n + 1) / 2)`. -/
theorem poissonConst_eq (n : ℕ) :
    poissonConst n = Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) := by
  rw [poissonConst_def, integral_rpow_neg_one_add_norm_sq (by simp), finrank_euclideanSpace_fin,
    show ((n : ℝ) + 1 - n) / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    ← Real.rpow_add Real.pi_pos, inv_div]
  ring_nf

/-- The Poisson normalizing constant is positive. -/
theorem poissonConst_pos (n : ℕ) : 0 < poissonConst n := by
  rw [poissonConst_eq]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)

/-- The normalized Euclidean **Poisson kernel** on `ℝⁿ`:
`P_t(x) = c_n t (t² + ‖x‖²)^{-(n+1)/2}`. -/
noncomputable def poissonKernel (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  poissonConst n * t * (t ^ 2 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)

/-- Unfolding lemma for `TauCeti.Carleson.poissonKernel`. -/
theorem poissonKernel_def (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    poissonKernel t x = poissonConst n * t * (t ^ 2 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := (rfl)

/-- The Poisson kernel vanishes at height zero. -/
@[simp] theorem poissonKernel_zero (x : EuclideanSpace ℝ (Fin n)) : poissonKernel 0 x = 0 := by
  simp [poissonKernel_def]

/-- The Poisson kernel is nonnegative for nonnegative height. -/
theorem poissonKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ poissonKernel t x :=
  mul_nonneg (mul_nonneg (poissonConst_pos n).le ht) (Real.rpow_nonneg (by positivity) _)

/-- The Poisson kernel is positive for positive height. -/
theorem poissonKernel_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    0 < poissonKernel t x :=
  mul_pos (mul_pos (poissonConst_pos n) ht) (Real.rpow_pos_of_pos (by positivity) _)

/-- Scaling: `poissonKernel t (t • x) = t ^ (-n) * poissonKernel 1 x` for `0 < t`. -/
theorem poissonKernel_smul {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    poissonKernel t (t • x) = t ^ (-(n : ℝ)) * poissonKernel 1 x := by
  simp only [poissonKernel_def, one_pow, mul_one, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  have hfac : t ^ 2 + t ^ 2 * ‖x‖ ^ 2 = t ^ 2 * (1 + ‖x‖ ^ 2) := by ring
  rw [hfac, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast t 2,
    ← Real.rpow_mul ht.le, Nat.cast_ofNat]
  have hexp : (2 : ℝ) * (-((n : ℝ) + 1) / 2) = -((n : ℝ) + 1) := by ring
  have ht1 : t * t ^ (-((n : ℝ) + 1)) = t ^ (-(n : ℝ)) := by
    have h := Real.rpow_add ht 1 (-((n : ℝ) + 1))
    rw [Real.rpow_one] at h
    rw [← h]; ring_nf
  rw [hexp]; linear_combination (poissonConst n * (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) * ht1

/-- For every `t`, the Poisson kernel `poissonKernel t` is integrable on `ℝⁿ`; at `t = 0` it
is identically zero. -/
theorem integrable_poissonKernel (t : ℝ) :
    Integrable (poissonKernel t : EuclideanSpace ℝ (Fin n) → ℝ) volume := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [funext poissonKernel_zero]
  · exact (integrable_rpow_neg_sq_add_norm_sq volume ht (by simp)).const_mul _

/-- For every `t > 0`, the Poisson kernel has total mass `1`. -/
theorem integral_poissonKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), poissonKernel t x = 1 := by
  have hcov := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun x : EuclideanSpace ℝ (Fin n) => poissonKernel t x) t (hR := ht.le)
  rw [finrank_euclideanSpace_fin] at hcov
  have hmul : ∫ x : EuclideanSpace ℝ (Fin n), poissonKernel t x =
      t ^ n * ∫ x : EuclideanSpace ℝ (Fin n), poissonKernel t (t • x) := by
    rw [hcov, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n ht.ne'), one_mul]
  have hsc : (fun x : EuclideanSpace ℝ (Fin n) => poissonKernel t (t • x)) =
      fun x => t ^ (-(n : ℝ)) * poissonKernel 1 x := funext (poissonKernel_smul ht)
  rw [hmul, hsc, integral_const_mul, ← mul_assoc, ← Real.rpow_natCast t n, ← Real.rpow_add ht]
  simp only [add_neg_cancel, Real.rpow_zero, one_mul, poissonKernel_def, one_pow, mul_one,
    integral_const_mul, poissonConst_def]
  have hpos := poissonConst_pos n
  rw [poissonConst_def] at hpos
  exact inv_mul_cancel₀ (inv_pos.1 hpos).ne'

end PoissonKernel

end TauCeti.Carleson
