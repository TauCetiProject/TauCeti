/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Mehler–Heine coefficients

In the Jacobi and Laguerre Mehler–Heine expansions, the coefficient
`TauCeti.mehlerHeineCoeff α n i` tends to the reciprocal gamma function at `α + i + 1`.
The recurrence in `i` gives a uniform bound even when `α` is a negative integer.

## Main results

* `TauCeti.tendsto_natCast_sub_div_natCast_cpow` gives the scaling limit for complex powers.
* `TauCeti.tendsto_mehlerHeineCoeff` gives the limit for fixed `i`.
* `TauCeti.add_mul_mehlerHeineCoeff_succ` relates successive coefficients without division by
  `α + i + 1`.
* `TauCeti.exists_eventually_norm_mehlerHeineCoeff_le` bounds all indices `i ≤ n` for large `n`.
-/

public section

open Filter Finset Polynomial Topology
open scoped Nat

namespace TauCeti

/-- The coefficient shared by the Jacobi and Laguerre Mehler–Heine expansions. -/
noncomputable def mehlerHeineCoeff (α : ℝ) (n i : ℕ) : ℂ :=
  (n : ℂ) ^ (-(α : ℂ)) * (ascPochhammer ℂ (n - i)).eval ((α : ℂ) + i + 1) /
    ((n - i)! * (n : ℂ) ^ i)

/-- The Pochhammer formula for the Mehler–Heine coefficient. -/
theorem mehlerHeineCoeff_def (α : ℝ) (n i : ℕ) :
    mehlerHeineCoeff α n i = (n : ℂ) ^ (-(α : ℂ)) *
      (ascPochhammer ℂ (n - i)).eval ((α : ℂ) + i + 1) / ((n - i)! * (n : ℂ) ^ i) := (rfl)

/-- A fixed shift of the numerator does not affect the limit of a complex power of `n / n`. -/
theorem tendsto_natCast_sub_div_natCast_cpow (s : ℂ) (i : ℕ) :
    Tendsto (fun n : ℕ => (((n - i : ℕ) : ℂ) / n) ^ s) atTop (𝓝 1) := by
  have hq : Tendsto (fun n : ℕ => ((n - i : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).const_sub (1 : ℝ)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop i, eventually_ne_atTop 0] with n hi hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [Nat.cast_sub hi]
    field_simp
  simpa using hq.ofReal.cpow (tendsto_const_nhds (x := s)) (by simp)

/-- For each `i`, the Mehler–Heine coefficient tends to `1 / Γ(α + i + 1)`. -/
theorem tendsto_mehlerHeineCoeff (α : ℝ) (i : ℕ) :
    Tendsto (fun n => mehlerHeineCoeff α n i) atTop (𝓝 (Complex.Gamma ((α : ℂ) + i + 1))⁻¹) := by
  have h := ((Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial
    ((α : ℂ) + i + 1)).comp (tendsto_sub_atTop_nat i)).mul
    (tendsto_natCast_sub_div_natCast_cpow ((α : ℂ) + i) i)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop i] with n hi
  have hm : ((n - i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hc : ((n - i : ℕ) : ℂ) ^ ((α : ℂ) + i) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hm)
  simp only [Function.comp_apply, mehlerHeineCoeff, add_sub_cancel_right]
  have hdiv := Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg (n - i))
    (Nat.cast_nonneg n) ((α : ℂ) + i)
  push_cast at hdiv
  rw [hdiv, Complex.cpow_add (x := (n : ℂ)) _ _ (Nat.cast_ne_zero.2 (by omega)),
    Complex.cpow_natCast, Complex.cpow_neg]
  field_simp

/-- The recurrence for successive Mehler–Heine coefficients. -/
theorem add_mul_mehlerHeineCoeff_succ (α : ℝ) {n i : ℕ} (hi : i < n) :
    ((α : ℂ) + i + 1) * mehlerHeineCoeff α n (i + 1) =
      ((n - i : ℕ) / n : ℂ) * mehlerHeineCoeff α n i := by
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  have hk' : n - (i + 1) = k := by omega
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [mehlerHeineCoeff, hk, hk', ascPochhammer_succ_left, eval_mul, eval_X, eval_comp,
    eval_add, eval_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring_nf

/-- The Mehler–Heine coefficient is bounded uniformly in `i ≤ n`, for all large `n`. -/
theorem exists_eventually_norm_mehlerHeineCoeff_le (α : ℝ) :
    ∃ B, ∀ᶠ n in atTop, ∀ i ≤ n, ‖mehlerHeineCoeff α n i‖ ≤ B := by
  set i₀ := ⌈|α|⌉₊
  let b : ℕ → ℝ := fun i => ‖(Complex.Gamma ((α : ℂ) + i + 1))⁻¹‖ + 1
  have hb : ∀ᶠ n in atTop, ∀ i ∈ range (i₀ + 1), ‖mehlerHeineCoeff α n i‖ ≤ b i :=
    (range (i₀ + 1)).eventually_all.2 fun i _ =>
      (tendsto_mehlerHeineCoeff α i).norm.eventually (eventually_le_nhds (lt_add_one _))
  refine ⟨∑ i ∈ range (i₀ + 1), b i, ?_⟩
  filter_upwards [hb] with n hn
  have hle : ∀ i ∈ range (i₀ + 1), ‖mehlerHeineCoeff α n i‖ ≤ ∑ i ∈ range (i₀ + 1), b i :=
      fun i hi =>
        (hn i hi).trans (single_le_sum (fun j _ => by positivity) hi)
  -- above `i₀` the factor `α + i + 1` is at least `1`, so the bound propagates upwards
  have hstep : ∀ k, i₀ + k ≤ n → ‖mehlerHeineCoeff α n (i₀ + k)‖ ≤ ‖mehlerHeineCoeff α n i₀‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hrec := congrArg norm (add_mul_mehlerHeineCoeff_succ α (n := n) (i := i₀ + k) (by omega))
      have hα : (1 : ℝ) ≤ ‖(α : ℂ) + ((i₀ + k : ℕ) : ℂ) + 1‖ := by
        have : (α : ℂ) + ((i₀ + k : ℕ) : ℂ) + 1 = ((α + (i₀ + k : ℕ) + 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |α| ≤ i₀ := Nat.le_ceil _
        have h2 : (i₀ : ℝ) ≤ (i₀ + k : ℕ) := by exact_mod_cast Nat.le_add_right i₀ k
        rw [abs_of_nonneg (by linarith [neg_abs_le α])]
        linarith [neg_abs_le α]
      have hq : ‖((n - (i₀ + k) : ℕ) / n : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
      rw [norm_mul, norm_mul] at hrec
      calc ‖mehlerHeineCoeff α n (i₀ + (k + 1))‖
          ≤ ‖(α : ℂ) + ((i₀ + k : ℕ) : ℂ) + 1‖ * ‖mehlerHeineCoeff α n (i₀ + k + 1)‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hα
        _ ≤ ‖mehlerHeineCoeff α n (i₀ + k)‖ := by
            rw [hrec]; exact mul_le_of_le_one_left (norm_nonneg _) hq
        _ ≤ ‖mehlerHeineCoeff α n i₀‖ := ih (by omega)
  intro i hi
  by_cases hi₀ : i ≤ i₀
  · exact hle i (mem_range.2 (by omega))
  · obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
    exact (hstep k hi).trans (hle i₀ (mem_range.2 (by omega)))

end TauCeti
