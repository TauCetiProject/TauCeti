/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Factorial bounds for `1/Γ(s + n)` and `1/(s)ₙ`

For every `σ > 1` and every `R`, there is a constant `C` with `‖1/Γ(s + n)‖ ≤ C σⁿ / n!` for all
`n : ℕ` and all `s` with `‖s‖ ≤ R`. For a single `s` this is
`Complex.exists_norm_inv_Gamma_add_natCast_le`. Such uniform bounds make series whose coefficients
contain `1/Γ(s + n)` converge locally uniformly in the parameter `s`.

For a single `s`, the reciprocal Pochhammer symbol `1/(s)ₙ` has the same bound. At
`s ∈ {0, -1, -2, …}` it holds with Lean's convention `1/0 = 0`, which makes `1/(s)ₙ` vanish for
`n > -s`.

## Main results

* `Complex.exists_norm_inv_Gamma_add_natCast_le_of_norm_le`: the uniform bound.
* `Complex.exists_norm_inv_ascPochhammer_eval_le`: the bound for `1/(s)ₙ`.

## Implementation notes

Fix `M ≥ R + 1`. The finitely many functions `1/Γ(s + n)`, `n < M`, and `1/Γ(s + M)` are bounded
on the closed ball, since `1/Γ` is entire. From `M` on,
`‖1/Γ(s + M + j)‖ ≤ ‖1/Γ(s + M)‖ / j!` (`Complex.norm_inv_Gamma_add_natCast_le_of_norm_le`), and
`(M + j)! = M! (M + 1)ⱼ ≤ M! A σʲ j!` by the bound for the single Pochhammer symbol
`(M + 1)ⱼ` (`Complex.exists_norm_ascPochhammer_eval_le`).
-/

public section

open scoped Nat

namespace Complex

/-- **A uniform bound for `1/Γ(s + n)`.** For every `σ > 1` and `R`, there is `C ≥ 0` with
`‖1/Γ(s + n)‖ ≤ C σⁿ / n!` for every `n : ℕ` and every `s` with `‖s‖ ≤ R`. -/
theorem exists_norm_inv_Gamma_add_natCast_le_of_norm_le (R : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ R → ∀ n : ℕ, ‖(Gamma (s + n))⁻¹‖ ≤ C * σ ^ n / n ! := by
  obtain ⟨M, hM⟩ := exists_nat_ge (R + 1)
  -- bounds on the closed ball for the first `M + 1` shifts
  choose B hB using fun n : ℕ => (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (differentiable_one_div_Gamma.comp
      (by fun_prop : Differentiable ℂ fun s : ℂ => s + n)).continuous.continuousOn
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le ((M + 1 : ℕ) : ℂ) hσ
  set C := ∑ n ∈ Finset.range M, |B n| * n ! + |B M| * A * (M ! : ℝ)
  have hC (n : ℕ) (hn : n < M) : |B n| * n ! ≤ C :=
    (Finset.single_le_sum (f := fun n => |B n| * n !) (fun _ _ => by positivity)
      (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, by positivity, fun s hs n => ?_⟩
  have hs' : s ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hs
  have hσn : 1 ≤ σ ^ n := one_le_pow₀ hσ.le
  rw [le_div_iff₀ (by positivity)]
  rcases lt_or_ge n M with hn | hn
  · calc ‖(Gamma (s + n))⁻¹‖ * n ! ≤ |B n| * n ! := by
          gcongr
          exact (hB n s hs').trans (le_abs_self _)
      _ ≤ C * 1 := by rw [mul_one]; exact hC n hn
      _ ≤ C * σ ^ n := by gcongr
  -- from `M` on, `‖1/Γ(s + M + j)‖ ≤ |B M| / j!` and `(M + j)! ≤ M! A σʲ j!`
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hΓ := norm_inv_Gamma_add_natCast_le_of_norm_le (s := s) (M := M) (by linarith)
    ((hB M s hs').trans (le_abs_self _)) j
  have hfac : ((M + j)! : ℝ) ≤ M ! * (A * σ ^ j * j !) := by
    have h := hA' j
    rw [ascPochhammer_nat_eq_natCast_ascFactorial, norm_natCast] at h
    calc ((M + j)! : ℝ) = M ! * ((M + 1).ascFactorial j : ℕ) := by
          rw [← Nat.factorial_mul_ascFactorial, Nat.cast_mul]
      _ ≤ M ! * (A * σ ^ j * j !) := by gcongr
  have hσj : σ ^ j ≤ σ ^ (M + j) := pow_le_pow_right₀ hσ.le (Nat.le_add_left j M)
  rw [Nat.cast_add, ← add_assoc]
  calc ‖(Gamma (s + M + j))⁻¹‖ * ((M + j)! : ℝ) ≤ |B M| / j ! * (M ! * (A * σ ^ j * j !)) := by
        gcongr
    _ = |B M| * A * M ! * σ ^ j := by field_simp
    _ ≤ C * σ ^ (M + j) := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

/-- For every complex `s` and every `σ > 1`, there is `C ≥ 0` with `‖1/(s)ₙ‖ ≤ C σⁿ / n!` for every
`n : ℕ`. At `s = -k` with `k : ℕ`, the terms with `n > k` are `1/0 = 0` by convention. -/
theorem exists_norm_inv_ascPochhammer_eval_le (s : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ‖((ascPochhammer ℂ n).eval s)⁻¹‖ ≤ C * σ ^ n / n ! := by
  by_cases hs : ∀ k : ℕ, s ≠ -k
  · obtain ⟨C, hC, hC'⟩ := exists_factorial_le_mul_pow_mul_norm_ascPochhammer_eval hs hσ
    refine ⟨C, hC, fun n => ?_⟩
    have hne := norm_pos_iff.2 (TauCeti.ascPochhammer_eval_ne_zero hs n)
    rw [norm_inv, inv_le_iff_one_le_mul₀ hne, div_mul_eq_mul_div, one_le_div₀ (by positivity)]
    exact hC' n
  · -- only the terms with `n ≤ k` are nonzero, and `C` is the sum of their quotients by `1 / n!`
    push Not at hs
    obtain ⟨k, rfl⟩ := hs
    refine ⟨∑ n ∈ Finset.range (k + 1), ‖((ascPochhammer ℂ n).eval (-k : ℂ))⁻¹‖ * n !,
      by positivity, fun n => ?_⟩
    rcases lt_or_ge k n with hn | hn
    · rw [ascPochhammer_eval_neg_natCast_of_lt hn, inv_zero, norm_zero]
      positivity
    · rw [le_div_iff₀ (by positivity)]
      refine (Finset.single_le_sum
        (f := fun n => ‖((ascPochhammer ℂ n).eval (-k : ℂ))⁻¹‖ * (n ! : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range_succ_iff.2 hn)).trans ?_
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hσ.le)

end Complex
