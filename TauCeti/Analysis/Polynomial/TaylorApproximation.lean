/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Polynomial approximation by Taylor's theorem

A function of class `C^(m + 1)` admits a degree-at-most-`m` polynomial approximation on
a closed interval, with uniform error controlled by the integral of the norm of its
`(m + 1)`st derivative.
-/

public section

open Set MeasureTheory Polynomial

namespace TauCeti

/-- For a real function of class `C^(m+1)`, its Taylor polynomial at the left endpoint
of `[a,b]` is a polynomial of degree at most `m` with the indicated uniform error
bound in terms of the integral of the absolute value of its top derivative. -/
theorem exists_polynomial_norm_sub_eval_le_integral_iteratedDeriv {m : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (m + 1 : ℕ) u) {a b : ℝ} (hab : a ≤ b) :
    ∃ p : degreeLT ℝ (m + 1), ∀ x ∈ Icc a b,
      ‖u x - (p : ℝ[X]).eval x‖ ≤
        ((b - a) ^ m / m.factorial) * ∫ t in a..b, ‖iteratedDeriv (m + 1) u t‖ := by
  let p : ℝ[X] := ∑ i ∈ Finset.range (m + 1),
    C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i u a) * (X - C a) ^ i
  have hp : p ∈ degreeLT ℝ (m + 1) := by
    apply mem_degreeLT_succ_iff_natDegree_le.2
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hi))
  refine ⟨⟨p, hp⟩, fun x hx ↦ ?_⟩
  have hEval : p.eval x = taylorWithinEval u m univ a x := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
      taylor_within_apply, iteratedDerivWithin_univ, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hEval]
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp only [taylorWithinEval_self, sub_self, norm_zero]
    exact mul_nonneg (by positivity : 0 ≤ (b - a) ^ m / (m.factorial : ℝ))
      (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
  have hc := hu.continuous_iteratedDeriv' (m + 1)
  have hrem := taylor_integral_remainder (x₀ := a) (x := x) (n := m) hu.contDiffOn
  rw [taylorWithinEval_uIcc_eq_univ hax.ne
    (hu.contDiffAt.of_le (by exact_mod_cast m.le_succ))] at hrem
  rw [hrem, intervalIntegral.integral_congr (g := fun t ↦
    ((x - t) ^ m / m.factorial) • iteratedDeriv (m + 1) u t) (fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hax.ne) hu.contDiffAt ht])]
  calc
    _ ≤ ∫ t in a..x, ‖((x - t) ^ m / (m.factorial : ℝ)) • iteratedDeriv (m + 1) u t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hax.le
    _ ≤ ∫ t in a..x, ((b - a) ^ m / m.factorial) * ‖iteratedDeriv (m + 1) u t‖ := by
      apply intervalIntegral.integral_mono_on hax.le
        (by apply Continuous.intervalIntegrable; fun_prop)
        ((hc.norm.const_mul _).intervalIntegrable _ _)
      intro t ht
      have hxt : 0 ≤ x - t := sub_nonneg.2 ht.2
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (x - t) ^ m / (m.factorial : ℝ))]
      gcongr <;> linarith [hx.2, ht.1]
    _ ≤ _ := by
      simp only [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl hax.le hx.2
          (ae_of_all _ fun t ↦ norm_nonneg _) (hc.norm.intervalIntegrable _ _)) (by positivity)

end TauCeti
