/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Polynomial
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.Analysis.Polynomial.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# The inverse inequality between the uniform and `L²` norms of polynomials

On a nondegenerate compact interval `[a, b]`, the values of a real polynomial of degree less
than `n` are bounded by its `L²` norm: there is a constant `C`, depending only on `n`, `a` and
`b`, with `p(t)² ≤ C ∫ₐᵇ p²` for every `t ∈ [a, b]`
(`Polynomial.exists_sq_eval_le_mul_integral_sq`). Both sides are norms on the
finite-dimensional space of such polynomials, so they are equivalent; the content is that
`∫ₐᵇ p²` vanishes only for `p = 0`.

Such inverse inequalities turn `L²` estimates for polynomial approximations, for instance
energy estimates for discontinuous Galerkin time steps, into pointwise estimates.
-/

public section

open MeasureTheory Set

namespace Polynomial

/-- The moment `∫ₐᵇ sⁱ p(s)` of a real polynomial is at most `max |a| |b| ^ i √(b - a)` times
the `L²` norm of `p` on `[a, b]`. -/
private theorem abs_integral_pow_mul_eval_le (i : ℕ) {a b : ℝ} (hab : a ≤ b) (p : ℝ[X]) :
    |∫ s in a..b, s ^ i * p.eval s| ≤
      max |a| |b| ^ i * (√(b - a) * √(∫ s in a..b, p.eval s ^ 2)) := by
  have hL1 : ∫ s in a..b, |p.eval s| ≤ √(b - a) * √(∫ s in a..b, p.eval s ^ 2) := by
    simpa only [sq_abs] using TauCeti.integral_le_sqrt_mul_sqrt_integral_sq
      (g := fun s ↦ |p.eval s|) hab ((p.continuous.abs.pow 2).intervalIntegrable a b)
  calc
    |∫ s in a..b, s ^ i * p.eval s| ≤ ∫ s in a..b, |s ^ i * p.eval s| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, max |a| |b| ^ i * |p.eval s| := by
      refine intervalIntegral.integral_mono_on hab
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s)
        (abs_le_max_abs_abs hs.1 hs.2) _) (abs_nonneg _)
    _ = max |a| |b| ^ i * ∫ s in a..b, |p.eval s| := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hL1 (pow_nonneg ((abs_nonneg a).trans (le_max_left _ _)) i)

/-- **Inverse inequality.** On a compact interval `[a, b]` with `a < b`, the squared values of
a real polynomial of degree less than `n` are bounded by a constant, depending only on `n`, `a`
and `b`, times the integral of its square over the interval. -/
theorem exists_sq_eval_le_mul_integral_sq (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ degreeLT ℝ n, ∀ t ∈ Icc a b,
      p.eval t ^ 2 ≤ C * ∫ s in a..b, p.eval s ^ 2 := by
  -- The values on `[a, b]` are controlled by the moments `∫ₐᵇ sⁱ p`, `i < n`, which vanish
  -- only for `p = 0` on polynomials of degree less than `n`.
  let D : ℝ[X] →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i : Fin n ↦
    intervalIntegralMulEval ((continuous_pow (i : ℕ)).intervalIntegrable (μ := volume) a b)
  let L : ℝ[X] →ₗ[ℝ] C(Icc a b, ℝ) := (toContinuousMapOnAlgHom (Icc a b)).toLinearMap
  have hker : degreeLT ℝ n ⊓ LinearMap.ker D ≤ LinearMap.ker L := by
    rintro p ⟨hp, hD⟩
    have hmom : ∀ i < n, ∫ s in a..b, p.eval s * s ^ i = 0 := fun i hi ↦ by
      have h := congrFun (LinearMap.mem_ker.1 hD) ⟨i, hi⟩
      simpa only [D, LinearMap.pi_apply, intervalIntegralMulEval_apply, mul_comm (p.eval _),
        Pi.zero_apply] using h
    have hsq := integral_mul_eval_eq_zero_of_moments (p.continuous.intervalIntegrable a b)
      hmom hp
    have hp0 : p = 0 := by
      by_contra hne
      exact (integral_eval_mul_self_pos hne hab).ne' hsq
    simp [hp0]
  obtain ⟨C₀, hC₀⟩ := LinearMap.exists_norm_le_mul_norm_of_inf_ker_le L hker
  -- Each moment is bounded by `K √(∫ₐᵇ p²)`.
  set R := max |a| |b|
  set K := (∑ i ∈ Finset.range n, R ^ i) * √(b - a)
  have hD (p : ℝ[X]) : ‖D p‖ ≤ K * √(∫ s in a..b, p.eval s ^ 2) := by
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun i ↦ ?_
    simp only [D, LinearMap.pi_apply, intervalIntegralMulEval_apply, Real.norm_eq_abs]
    have hRi : R ^ (i : ℕ) ≤ ∑ j ∈ Finset.range n, R ^ j :=
      Finset.single_le_sum (f := fun j ↦ R ^ j)
        (fun j _ ↦ pow_nonneg ((abs_nonneg a).trans (le_max_left _ _)) j)
        (Finset.mem_range.2 i.isLt)
    refine (abs_integral_pow_mul_eval_le i hab.le p).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRi (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  refine ⟨(|C₀| * K) ^ 2, sq_nonneg _, fun p hp t ht ↦ ?_⟩
  have hI : 0 ≤ ∫ s in a..b, p.eval s ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hval : |p.eval t| ≤ |C₀| * K * √(∫ s in a..b, p.eval s ^ 2) :=
    calc
      |p.eval t| = ‖L p ⟨t, ht⟩‖ := by simp [L, Real.norm_eq_abs]
      _ ≤ ‖L p‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ C₀ * ‖D p‖ := hC₀ p hp
      _ ≤ |C₀| * ‖D p‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |C₀| * (K * √(∫ s in a..b, p.eval s ^ 2)) :=
        mul_le_mul_of_nonneg_left (hD p) (abs_nonneg _)
      _ = _ := by ring
  calc
    p.eval t ^ 2 = |p.eval t| ^ 2 := (sq_abs _).symm
    _ ≤ (|C₀| * K * √(∫ s in a..b, p.eval s ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hval 2
    _ = (|C₀| * K) ^ 2 * ∫ s in a..b, p.eval s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI]

end Polynomial
