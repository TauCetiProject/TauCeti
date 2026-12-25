/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Quadrature.Romberg.Basic
public import TauCeti.NumericalAnalysis.Quadrature.Romberg.Kernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# The error of Romberg integration

For `k ≤ i` and `f` of class `C^{2k+2}` on `[a, b]`, the entry `T_{i,k}` of the Romberg tableau
satisfies

`T_{i,k} - ∫_a^b f = (b - a) h_{i-k}² ⋯ h_i² (-1)^k B_{2k+2}/(2k+2)! f^{(2k+2)}(ξ)`

for some `ξ ∈ (a, b)`, where `h_j = (b - a) / 2 ^ j` and derivatives are taken within `[a, b]`.

The first step writes the error as an integral of `f^{(2k+2)}` against the kernel
`TauCeti.rombergKernel k`, stretched to the coarsest mesh width `H = h_{i-k}` of the entry. It is an
induction on the column: column `0` is the Euler–Maclaurin formula of order two, and in the
recurrence for column `k + 1` the difference of two copies of the kernel of column `k` is the second
derivative of the kernel of column `k + 1`, so that two integrations by parts move two derivatives
to `f`. Their boundary terms vanish because the kernel and its derivative are zero at the mesh
points. As the kernel is nonnegative (`TauCeti.rombergKernel_nonneg`), the mean value theorem for
integrals applies, and the constant is read off from `x ^ (2k+2)`.

The kernel being nonnegative also shows that Romberg integration overestimates the integral of a
function whose derivative of order `2k + 2` is nonnegative.

## Main statements

* `TauCeti.romberg_sub_integral_eq_integral_rombergKernel`: the kernel form of the error.
* `TauCeti.exists_romberg_sub_integral_eq`: the mean value form of the error.
* `TauCeti.integral_le_romberg`: the sign of the error.
* `TauCeti.abs_romberg_sub_integral_le`: the error bound.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §3.4, (3.4.7).
* H. Brass and K. Petras, *Quadrature Theory*, AMS, 2011, Theorem 7.6.5.
-/

public section

open Finset MeasureTheory
open scoped Nat

namespace TauCeti

variable {f : ℝ → ℝ} {a b : ℝ} {i k : ℕ}

/-- **Two integrations by parts against a Romberg kernel.** For a mesh of `N` cells of width
`h = (b - a) / N` on `[a, b]`, all boundary terms vanish. -/
private theorem integral_rombergKernel_sub_mul (hab : a < b) {N : ℕ} (hN : 0 < N) (k m : ℕ)
    (hf : ContDiffOn ℝ (m + 2 : ℕ) f (Set.Icc a b)) :
    ∫ x in a..b, (4 ^ (k + 1) - 1)⁻¹ * (rombergKernel k (2 * (N * (x - a) / (b - a))) -
        rombergKernel k (N * (x - a) / (b - a))) * iteratedDerivWithin m f (Set.Icc a b) x =
      ((b - a) / N) ^ 2 * ∫ x in a..b, rombergKernel (k + 1) (N * (x - a) / (b - a)) *
        iteratedDerivWithin (m + 2) f (Set.Icc a b) x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hba : 0 < b - a := sub_pos.2 hab
  set c := (N : ℝ) / (b - a) with hc
  have hc0 : c ≠ 0 := (div_pos hN' hba).ne'
  have hu (x : ℝ) : N * (x - a) / (b - a) = c * (x - a) := by rw [hc]; ring
  have hub : c * (b - a) = (N : ℤ) := by rw [hc, div_mul_cancel₀ _ hba.ne', Int.cast_natCast]
  simp only [hu]
  -- The derivatives of the stretched kernel and of `f`.
  have hcomp {g g' : ℝ → ℝ} (hg : ∀ u, HasDerivAt g (g' u) u) (x : ℝ) :
      HasDerivAt (fun x ↦ g (c * (x - a))) (c * g' (c * (x - a))) x := by
    have h := (hg (c * (x - a))).comp x (((hasDerivAt_id x).sub_const a).const_mul c)
    simpa only [Function.comp_def, id, mul_one, mul_comm _ c] using h
  have hK := hcomp fun u ↦ ((hasDerivAt_rombergKernel_succ k u).differentiableAt).hasDerivAt
  have hK' := hcomp (hasDerivAt_deriv_rombergKernel_succ k)
  have hF {j : ℕ} (hj : j ≤ m + 2) :
      ContinuousOn (iteratedDerivWithin j f (Set.Icc a b)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    exact hf.continuousOn_iteratedDerivWithin_Icc (by exact_mod_cast hj)
  have hF' {j : ℕ} (hj : j < m + 2) (x : ℝ) (hx : x ∈ Set.Ioo (min a b) (max a b)) :
      HasDerivAt (iteratedDerivWithin j f (Set.Icc a b))
        (iteratedDerivWithin (j + 1) f (Set.Icc a b) x) x := by
    rw [min_eq_left hab.le, max_eq_right hab.le] at hx
    exact hf.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hj) (Icc_mem_nhds hx.1 hx.2)
  have hcK : Continuous fun x ↦ rombergKernel (k + 1) (c * (x - a)) := by fun_prop
  have hcK' : Continuous fun x ↦ deriv (rombergKernel (k + 1)) (c * (x - a)) :=
    continuous_iff_continuousAt.2 fun x ↦ (hK' x).continuousAt
  have hcK'' : Continuous fun x ↦ c * ((4 ^ (k + 1) - 1)⁻¹ *
      (rombergKernel k (2 * (c * (x - a))) - rombergKernel k (c * (x - a)))) := by fun_prop
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcK.continuousOn
    (hF (by omega)) (fun x _ ↦ hK x) (hF' (by omega : m + 1 < m + 2))
    ((hcK'.const_mul c).intervalIntegrable a b) (hF le_rfl).intervalIntegrable
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcK'.continuousOn
    (hF (by omega)) (fun x _ ↦ hK' x) (hF' (by omega : m < m + 2))
    (hcK''.intervalIntegrable a b) (hF (by omega)).intervalIntegrable
  simp only [hub, sub_self, mul_zero, rombergKernel_intCast, rombergKernel_apply_zero,
    deriv_rombergKernel_intCast, zero_mul, zero_sub, mul_assoc,
    intervalIntegral.integral_const_mul] at h₁ h₂
  have h0 : deriv (rombergKernel (k + 1)) 0 = 0 := mod_cast deriv_rombergKernel_intCast (k + 1) 0
  rw [h0, zero_mul, neg_zero, zero_sub] at h₂
  have hh : (b - a) / N = c⁻¹ := by rw [hc, inv_div]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hh, show m + 2 = m + 1 + 1 from rfl, h₁, h₂]
  field_simp

/-- The dyadic form of `integral_rombergKernel_sub_mul`: halving a mesh of `2 ^ j` cells. -/
private theorem integral_rombergKernel_dyadic_sub (hab : a < b) (j k m : ℕ)
    (hf : ContDiffOn ℝ (m + 2 : ℕ) f (Set.Icc a b)) :
    (4 ^ (k + 1) - 1)⁻¹ * ((∫ x in a..b, rombergKernel k (2 ^ (j + 1) * (x - a) / (b - a)) *
        iteratedDerivWithin m f (Set.Icc a b) x) -
      ∫ x in a..b, rombergKernel k (2 ^ j * (x - a) / (b - a)) *
        iteratedDerivWithin m f (Set.Icc a b) x) =
      ((b - a) / 2 ^ j) ^ 2 * ∫ x in a..b, rombergKernel (k + 1) (2 ^ j * (x - a) / (b - a)) *
        iteratedDerivWithin (m + 2) f (Set.Icc a b) x := by
  have hibp := integral_rombergKernel_sub_mul hab (N := 2 ^ j) (by positivity) k m hf
  push_cast at hibp
  have hint (n : ℕ) : IntervalIntegrable (fun x ↦ rombergKernel k (2 ^ n * (x - a) / (b - a)) *
      iteratedDerivWithin m f (Set.Icc a b) x) volume a b :=
    (hf.intervalIntegrable_iteratedDerivWithin_Icc (by norm_cast; omega) hab.le).continuousOn_mul
      (by fun_prop)
  rw [← hibp, ← intervalIntegral.integral_sub (hint _) (hint _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hx : 2 * (2 ^ j * (x - a) / (b - a)) = 2 ^ (j + 1) * (x - a) / (b - a) := by ring
  simp only [hx]
  ring

/-- **The kernel form of the Romberg error.** For `a ≤ b`, `k ≤ i` and `f` of class `C^{2k+2}` on
`[a, b]`, the error of the entry `T_{i,k}` is
`T_{i,k} - ∫_a^b f = H^{2k+2} ∫_a^b K_k((x - a)/H) f^{(2k+2)}(x) dx`, where `H = (b - a) / 2^{i-k}`
is the coarsest mesh width used and `K_k` is `rombergKernel k`. -/
theorem romberg_sub_integral_eq_integral_rombergKernel (hab : a ≤ b) (hki : k ≤ i)
    (hf : ContDiffOn ℝ (2 * k + 2 : ℕ) f (Set.Icc a b)) :
    romberg f a b i k - (∫ x in a..b, f x) = ((b - a) / 2 ^ (i - k)) ^ (2 * k + 2) *
      ∫ x in a..b, rombergKernel k (2 ^ (i - k) * (x - a) / (b - a)) *
        iteratedDerivWithin (2 * k + 2) f (Set.Icc a b) x := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  induction k generalizing i with
  | zero =>
    have h := trapezoidal_error_eq_eulerMaclaurin hab.le le_rfl (N := 2 ^ i) (by positivity) hf
    rw [trapezoidal_error, Ico_self, sum_empty, zero_add] at h
    rw [romberg_zero, h, div_mul_eq_mul_div, mul_div_assoc, ← intervalIntegral.integral_div]
    simp only [mul_one, mul_zero, zero_add, Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat,
      bernoulliFun_two, bernoulli_two, rombergKernel_zero, Nat.factorial_two]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    push_cast
    ring
  | succ k ih =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + (k + 1) := ⟨i - (k + 1), by omega⟩
    have hf' : ContDiffOn ℝ (2 * k + 2 : ℕ) f (Set.Icc a b) := hf.of_le (by norm_cast; omega)
    have h₁ := ih (i := j + (k + 1)) (by omega) hf'
    have h₂ := ih (i := j + (k + 1) - 1) (by omega) hf'
    rw [show j + (k + 1) - k = j + 1 by omega] at h₁
    rw [show j + (k + 1) - 1 - k = j by omega] at h₂
    rw [Nat.add_sub_cancel]
    have hpow : ((b - a) / 2 ^ (j + 1)) ^ (2 * k + 2) * 4 ^ (k + 1) =
        ((b - a) / 2 ^ j) ^ (2 * k + 2) := by
      rw [show (4 : ℝ) ^ (k + 1) = 2 ^ (2 * k + 2) by rw [← mul_add_one, pow_mul]; norm_num,
        ← mul_pow, pow_succ 2 j, ← div_div, div_mul_cancel₀ _ two_ne_zero]
    have h4 : (4 : ℝ) ^ (k + 1) - 1 ≠ 0 :=
      sub_ne_zero.2 (one_lt_pow₀ (by norm_num) (by omega)).ne'
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring, pow_add _ (2 * k + 2) 2, mul_assoc,
      ← integral_rombergKernel_dyadic_sub hab j k (2 * k + 2) hf, romberg_succ, ← hpow]
    rw [← hpow] at h₂
    field_simp
    linear_combination (4 : ℝ) ^ (k + 1) * h₁ - h₂

/-- The constant of the Romberg error is the integral of the stretched kernel. -/
private theorem rombergKernel_const_eq (hab : a < b) (hki : k ≤ i) :
    ((b - a) / 2 ^ (i - k)) ^ (2 * k + 2) *
        ∫ x in a..b, rombergKernel k (2 ^ (i - k) * (x - a) / (b - a)) =
      (b - a) * (∏ j ∈ Icc (i - k) i, ((b - a) / 2 ^ j) ^ 2) *
        ((-1) ^ k * (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2)!) := by
  have hd (x) (hx : x ∈ Set.Icc a b) :
      iteratedDerivWithin (2 * k + 2) (fun x : ℝ ↦ x ^ (2 * k + 2)) (Set.Icc a b) x =
        (2 * k + 2)! := by
    rw [iteratedDerivWithin_pow hx (uniqueDiffOn_Icc hab), Nat.descFactorial_self]
    simp
  have hf : ContDiffOn ℝ (2 * k + 2 : ℕ) (fun x : ℝ ↦ x ^ (2 * k + 2)) (Set.Icc a b) := by
    fun_prop
  have h := romberg_sub_integral_eq_integral_rombergKernel hab.le hki hf
  rw [romberg_sub_integral_of_iteratedDerivWithin_eq_const hab.le hki hf
    fun x hx ↦ hd x (Set.Ioo_subset_Icc_self hx), intervalIntegral.integral_congr
    (g := fun x ↦ rombergKernel k (2 ^ (i - k) * (x - a) / (b - a)) * (2 * k + 2)!)
    fun x hx ↦ by simp only [hd x (Set.uIcc_of_le hab.le ▸ hx)],
    intervalIntegral.integral_mul_const, ← mul_assoc] at h
  exact (mul_right_cancel₀ (by positivity) h).symm

/-- **The error of Romberg integration.** For `a < b`, `k ≤ i` and `f` of class `C^{2k+2}` on
`[a, b]`, with `h_j = (b - a) / 2 ^ j`, there is `ξ ∈ (a, b)` with
`T_{i,k} - ∫_a^b f = (b - a) h_{i-k}² ⋯ h_i² (-1)^k B_{2k+2}/(2k+2)! f^{(2k+2)}(ξ)`, the derivative
taken within `[a, b]`. -/
theorem exists_romberg_sub_integral_eq (hab : a < b) (hki : k ≤ i)
    (hf : ContDiffOn ℝ (2 * k + 2 : ℕ) f (Set.Icc a b)) :
    ∃ ξ ∈ Set.Ioo a b, romberg f a b i k - (∫ x in a..b, f x) =
      (b - a) * (∏ j ∈ Icc (i - k) i, ((b - a) / 2 ^ j) ^ 2) *
        ((-1) ^ k * (bernoulli (2 * k + 2) : ℝ) / (2 * k + 2)!) *
          iteratedDerivWithin (2 * k + 2) f (Set.Icc a b) ξ := by
  have hF := hf.continuousOn_iteratedDerivWithin_Icc le_rfl
  have hK : Continuous fun x ↦ rombergKernel k (2 ^ (i - k) * (x - a) / (b - a)) := by fun_prop
  obtain ⟨ξ, hξ, h⟩ := exists_eq_const_mul_setIntegral_of_nonneg (μ := volume)
    (isConnected_Ioo hab) measurableSet_Ioo (hF.mono Set.Ioo_subset_Icc_self)
    ((hK.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioo_subset_Icc_self)
    (((hF.mul hK.continuousOn).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self)
    fun x _ ↦ rombergKernel_nonneg k _
  refine ⟨ξ, hξ, ?_⟩
  simp only [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab.le,
    mul_comm (iteratedDerivWithin _ _ _ _)] at h
  rw [romberg_sub_integral_eq_integral_rombergKernel hab.le hki hf, h,
    ← rombergKernel_const_eq hab hki, mul_assoc]

/-- **The sign of the Romberg error.** If the derivative of order `2k + 2` of `f` is nonnegative on
`(a, b)`, the Romberg entries of column `k` are at least the integral of `f`. -/
theorem integral_le_romberg (hab : a ≤ b) (hki : k ≤ i)
    (hf : ContDiffOn ℝ (2 * k + 2 : ℕ) f (Set.Icc a b))
    (h0 : ∀ x ∈ Set.Ioo a b, 0 ≤ iteratedDerivWithin (2 * k + 2) f (Set.Icc a b) x) :
    ∫ x in a..b, f x ≤ romberg f a b i k := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨ξ, hξ, h⟩ := exists_romberg_sub_integral_eq hab hki hf
  rw [← sub_nonneg, h, ← rombergKernel_const_eq hab hki]
  have hint : 0 ≤ ∫ x in a..b, rombergKernel k (2 ^ (i - k) * (x - a) / (b - a)) :=
    intervalIntegral.integral_nonneg hab.le fun x _ ↦ rombergKernel_nonneg k _
  exact mul_nonneg (by positivity) (h0 ξ hξ)

/-- **The Romberg error bound.** If the derivative of order `2k + 2` of `f` is at most `M` in
absolute value on `(a, b)`, then
`|T_{i,k} - ∫_a^b f| ≤ (b - a) h_{i-k}² ⋯ h_i² |B_{2k+2}|/(2k+2)! M` with
`h_j = (b - a) / 2 ^ j`. -/
theorem abs_romberg_sub_integral_le (hab : a ≤ b) (hki : k ≤ i)
    (hf : ContDiffOn ℝ (2 * k + 2 : ℕ) f (Set.Icc a b)) {M : ℝ}
    (hM : ∀ x ∈ Set.Ioo a b, |iteratedDerivWithin (2 * k + 2) f (Set.Icc a b) x| ≤ M) :
    |romberg f a b i k - ∫ x in a..b, f x| ≤
      (b - a) * (∏ j ∈ Icc (i - k) i, ((b - a) / 2 ^ j) ^ 2) *
        (|(bernoulli (2 * k + 2) : ℝ)| / (2 * k + 2)!) * M := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨ξ, hξ, h⟩ := exists_romberg_sub_integral_eq hab hki hf
  have hba := sub_pos.2 hab
  have hP : 0 ≤ ∏ j ∈ Icc (i - k) i, ((b - a) / 2 ^ j) ^ 2 := prod_nonneg fun j _ ↦ by positivity
  rw [h, abs_mul, abs_mul _ ((-1) ^ k * _ / _), abs_of_nonneg (mul_nonneg hba.le hP), abs_div,
    abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast]
  gcongr
  exact hM ξ hξ

end TauCeti
