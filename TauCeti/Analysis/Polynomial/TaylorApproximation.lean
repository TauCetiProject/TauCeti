/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.DegreeLT
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Polynomial approximation by Taylor's theorem

A function of class `C^(m + 1)` admits a degree-at-most-`m` polynomial approximation on
a closed interval, with uniform error controlled by the integral of the norm of its
`(m + 1)`st derivative (`TauCeti.exists_polynomial_norm_sub_eval_le_integral_iteratedDeriv`).

If the function is only continuous at the left endpoint `a` and its `(m + 1)`st derivative grows at
most like `(t - a) ^ (β - (m + 1))`, `β > 0`, there is still such a polynomial with error
`O((b - a) ^ β)` (`ContDiffOn.exists_polynomial_abs_sub_eval_le_rpow`). Both use the Taylor
polynomial at an endpoint, which `TauCeti.exists_polynomial_eval_eq_taylorWithinEval` gives as an
element of `ℝ[X]`.
-/

public section

open Set MeasureTheory Polynomial Filter Topology

namespace TauCeti

/-- The Taylor polynomial of order `m` of a real function is the evaluation of a polynomial of
degree at most `m`. -/
theorem exists_polynomial_eval_eq_taylorWithinEval (u : ℝ → ℝ) (m : ℕ) (s : Set ℝ) (a : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ ∀ x, p.eval x = taylorWithinEval u m s a x := by
  refine ⟨∑ i ∈ Finset.range (m + 1),
    C ((i.factorial : ℝ)⁻¹ * iteratedDerivWithin i u s a) * (X - C a) ^ i, ?_, fun x ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hi))
  · simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, taylor_within_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A real function of class `C^(m+1)` admits a polynomial approximation of degree at most
`m` on `[a, b]`. The uniform error is bounded by `(b - a)^m / m!` times the integral of
the absolute value of its `(m + 1)`st derivative. -/
theorem exists_polynomial_norm_sub_eval_le_integral_iteratedDeriv {m : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (m + 1 : ℕ) u) {a b : ℝ} (hab : a ≤ b) :
    ∃ p : degreeLT ℝ (m + 1), ∀ x ∈ Icc a b,
      ‖u x - (p : ℝ[X]).eval x‖ ≤
        ((b - a) ^ m / m.factorial) * ∫ t in a..b, ‖iteratedDeriv (m + 1) u t‖ := by
  obtain ⟨p, hp, hEval⟩ := exists_polynomial_eval_eq_taylorWithinEval u m univ a
  refine ⟨⟨p, mem_degreeLT_succ_iff_natDegree_le.2 hp⟩, fun x hx ↦ ?_⟩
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

/-- **Polynomial approximation at a power singularity.** Let `f` be continuous on `[a, b]` and of
class `C^(n + 1)` on `(a, b]`, with `|f^(n + 1)(t)| ≤ M (t - a) ^ (β - (n + 1))` for some `β > 0`.
Then some polynomial of degree at most `n` differs from `f` by at most `M (b - a) ^ β / (n! β)` on
`[a, b]`. For `b < a` this is empty. -/
theorem _root_.ContDiffOn.exists_polynomial_abs_sub_eval_le_rpow {f : ℝ → ℝ} {n : ℕ}
    {a b β M : ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Ioc a b)) (hfc : ContinuousOn f (Icc a b))
    (hβ : 0 < β)
    (hM : ∀ t ∈ Ioc a b,
      |iteratedDerivWithin (n + 1) f (Ioc a b) t| ≤ M * (t - a) ^ (β - (n + 1 : ℕ))) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ x ∈ Icc a b, |f x - p.eval x| ≤ M * (b - a) ^ β / (n.factorial * β) := by
  rcases le_or_gt b a with hba | hab
  · refine ⟨C (f a), by simp, fun x hx ↦ ?_⟩
    rw [le_antisymm (hx.2.trans hba) hx.1, le_antisymm hba (hx.1.trans hx.2)]
    simp [Real.zero_rpow hβ.ne']
  obtain ⟨p, hp, heval⟩ := exists_polynomial_eval_eq_taylorWithinEval f n (Ioc a b) b
  refine ⟨p, hp, ?_⟩
  -- By continuity it is enough to consider the interior.
  rw [← closure_Ioo hab.ne]
  refine le_on_closure (fun x hx ↦ ?_)
    (.abs (.sub (by rwa [closure_Ioo hab.ne]) p.continuousOn)) continuousOn_const
  have hsub : uIcc b x ⊆ Ioc a b := by
    rw [uIcc_of_ge hx.2.le]
    exact fun t ht ↦ ⟨hx.1.trans_le ht.1, ht.2⟩
  have hnear : uIcc b x =ᶠ[𝓝[≠] b] Ioc a b := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx.2)] with t ht
    rw [uIcc_of_ge hx.2.le]
    exact and_congr_left fun _ ↦ iff_of_true (mem_Ioi.1 ht).le (hx.1.trans ht)
  rw [heval, ← taylorWithinEval_congr_set hnear, taylor_integral_remainder (hf.mono hsub),
    intervalIntegral.integral_symm, abs_neg]
  have hM₀ : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM b ⟨hab, le_rfl⟩))
    (Real.rpow_pos_of_pos (sub_pos.2 hab) _)
  have hint : IntervalIntegrable (fun t ↦ (t - a) ^ (β - 1)) volume x b := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := x - a) (b := b - a)
      (r := β - 1) (by linarith)).comp_sub_right a
  have hbound (t : ℝ) (ht : t ∈ Ioc x b) :
      ‖((x - t) ^ n / (n.factorial : ℝ)) • iteratedDerivWithin (n + 1) f (uIcc b x) t‖ ≤
        M / n.factorial * (t - a) ^ (β - 1) := by
    have hta : 0 < t - a := sub_pos.2 (hx.1.trans ht.1)
    have ht' : t ∈ uIcc b x := by rw [uIcc_of_ge hx.2.le]; exact ⟨ht.1.le, ht.2⟩
    rw [hf.iteratedDerivWithin_eq_of_subset le_rfl hsub (uniqueDiffOn_uIcc hx.2.ne')
      (uniqueDiffOn_Ioc _ _) ht', norm_smul, norm_div, norm_pow, Real.norm_natCast]
    calc _ ≤ (t - a) ^ n / n.factorial * (M * (t - a) ^ (β - (n + 1 : ℕ))) := by
          have hxt : ‖x - t‖ ≤ t - a := by
            rw [Real.norm_of_nonpos (sub_nonpos.2 ht.1.le)]
            linarith [hx.1]
          gcongr
          exact hM t ⟨hx.1.trans ht.1, ht.2⟩
      _ = M / n.factorial * (t - a) ^ (β - 1) := by
          rw [show β - 1 = (n : ℝ) + (β - (n + 1 : ℕ)) by push_cast; ring, Real.rpow_add hta,
            Real.rpow_natCast]
          ring
  refine (intervalIntegral.norm_integral_le_of_norm_le hx.2.le (ae_of_all _ hbound)
    (hint.const_mul _)).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ (β - 1)),
    integral_rpow (.inl (by linarith)), sub_add_cancel]
  calc _ ≤ M / n.factorial * ((b - a) ^ β / β) := by
        gcongr
        exact sub_le_self _ (Real.rpow_nonneg (sub_nonneg.2 hx.1.le) _)
    _ = _ := by field_simp

end TauCeti
