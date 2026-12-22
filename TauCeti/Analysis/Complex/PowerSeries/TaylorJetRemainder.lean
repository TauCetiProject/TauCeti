/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
public import TauCeti.Analysis.SpecificLimits.DescFactorialGeometric

/-!
# Higher Taylor-jet remainder bounds

The Taylor series for every iterated derivative of a holomorphic function converges on its
disc, about any centre `c`. Differentiating the finite Taylor polynomial gives an exact tail
for the `j`-th Taylor error. For a function continuous on the closed disc about zero and bounded
by `M` on its boundary, a Cauchy coefficient estimate bounds this error at every `‖q‖ ≤ r < ρ`
by a finite binomial/descending-factorial sum. These results include all `j` and `N`, including
`j > N`, and retain the convention `0 ^ 0 = 1`. Absolute summability is asserted pointwise.

The main endpoints are `Complex.hasSum_iteratedDeriv_taylorRemainder` and
`Complex.norm_iteratedDeriv_sub_taylorPolynomial_le`.
-/

public section

namespace Complex

open scoped BigOperators

noncomputable section

/-- The `j`-th derivative of a holomorphic function is represented by the shifted Taylor
series on the same disc. -/
theorem hasSum_iteratedDeriv_taylorSeries {H : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball c ρ)) (j : ℕ) {q : ℂ}
    (hq : q ∈ Metric.ball c ρ) :
    HasSum (fun n : ℕ ↦ iteratedDeriv (n + j) H c / n.factorial * (q - c) ^ n)
      (iteratedDeriv j H q) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv j H) (Metric.ball c ρ) := by
    induction j with
    | zero => simpa using hH
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv Metric.isOpen_ball
  convert Complex.hasSum_taylorSeries_on_ball hd hq using 1
  funext n
  rw [TauCeti.iteratedDeriv_iteratedDeriv]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The explicit `j`-th derivative of a finite Taylor polynomial. -/
theorem iteratedDeriv_taylorPolynomial (H : ℂ → ℂ) (N j : ℕ) (c q : ℂ) :
    iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N, iteratedDeriv n H c / n.factorial * (z - c) ^ n) q =
      ∑ n ∈ Finset.range N,
        (n.descFactorial j : ℂ) * (iteratedDeriv n H c / n.factorial) * (q - c) ^ (n - j) := by
  rw [iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_sub_const j (fun z : ℂ ↦ z ^ n) c, iteratedDeriv_pow]
    ring
  · intro n _
    fun_prop

/-- The Taylor-jet error is exactly the tail of the differentiated Taylor series. -/
theorem hasSum_iteratedDeriv_taylorRemainder {H : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball c ρ)) {q : ℂ}
    (hq : q ∈ Metric.ball c ρ) (j N : ℕ) :
    HasSum
      (fun n : ℕ ↦ (((n + N).descFactorial j : ℕ) : ℂ) *
        (iteratedDeriv (n + N) H c / (n + N).factorial) * (q - c) ^ (n + N - j))
      (iteratedDeriv j H q - iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
          iteratedDeriv n H c / n.factorial * (z - c) ^ n) q) := by
  have hs : HasSum
      (fun n : ℕ ↦ (n.descFactorial j : ℂ) *
        (iteratedDeriv n H c / n.factorial) * (q - c) ^ (n - j))
      (iteratedDeriv j H q) := by
    rw [← TauCeti.hasSum_nat_add_iff_of_eq_zero j (fun n hn ↦ by
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hn])]
    convert hasSum_iteratedDeriv_taylorSeries hH j hq using 1
    · funext n
      rw [Nat.add_sub_cancel]
      have hfac : (n + j).factorial = n.factorial * (n + j).descFactorial j := by
        simpa [Nat.add_sub_cancel] using
          (Nat.factorial_mul_descFactorial (Nat.le_add_left j n)).symm
      rw [hfac]
      push_cast
      field_simp
  rw [iteratedDeriv_taylorPolynomial]
  exact (hasSum_nat_add_iff' N).mpr hs

private lemma norm_taylorJetTerm_le {H : ℂ → ℂ} {ρ M r : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hrρ : r < ρ) {q : ℂ} (hq : ‖q‖ ≤ r)
    (j N : ℕ) (n : ℕ) :
    ‖(((n + N).descFactorial j : ℕ) : ℂ) *
        (iteratedDeriv (n + N) H 0 / (n + N).factorial) * q ^ (n + N - j)‖ ≤
      (M / ρ ^ j) * (((n + N).descFactorial j : ℝ) *
        (r / ρ) ^ (n + N - j)) := by
  by_cases hn : j ≤ n + N
  · have hr0 : 0 ≤ r := (norm_nonneg q).trans hq
    have hρ : 0 < ρ := hr0.trans_lt hrρ
    have hM0 : 0 ≤ M := by
      have hsphere : (ρ : ℂ) ∈ Metric.sphere (0 : ℂ) ρ := by
        rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact (norm_nonneg (H ρ)).trans (hM ρ hsphere)
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (n + N) hρ hH hM
    have hfac : (0 : ℝ) < (n + N).factorial := Nat.cast_pos.mpr (n + N).factorial_pos
    have hpow : ρ ^ (n + N) = ρ ^ j * ρ ^ (n + N - j) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      _ = ((n + N).descFactorial j : ℝ) *
            (‖iteratedDeriv (n + N) H 0‖ / (n + N).factorial) *
              ‖q‖ ^ (n + N - j) := by simp [norm_pow]
      _ ≤ ((n + N).descFactorial j : ℝ) *
            (((n + N).factorial * M / ρ ^ (n + N)) / (n + N).factorial) *
              r ^ (n + N - j) := by gcongr
      _ = (M / ρ ^ j) * ((n + N).descFactorial j : ℝ) *
            (r / ρ) ^ (n + N - j) := by
              rw [hpow, div_pow]
              field_simp [hρ.ne', hfac.ne']
      _ = _ := by ring
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hn)]

/-- For a function holomorphic on the disc, each `q` with
`‖q‖ ≤ r < ρ` has a summable series of norms for the differentiated Taylor tail. -/
theorem summable_norm_iteratedDeriv_taylorRemainder {H : ℂ → ℂ} {ρ r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 ρ))
    (hrρ : r < ρ) {q : ℂ} (hq : ‖q‖ ≤ r)
    (j N : ℕ) :
    Summable (fun n : ℕ ↦ ‖(((n + N).descFactorial j : ℕ) : ℂ) *
      (iteratedDeriv (n + N) H 0 / (n + N).factorial) * q ^ (n + N - j)‖) := by
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hq
  obtain ⟨R, hrR, hRρ⟩ := exists_between hrρ
  have hR : 0 < R := hr0.trans_lt hrR
  have hH' : DiffContOnCl ℂ H (Metric.ball 0 R) :=
    (hH.mono (by
      rw [closure_ball (0 : ℂ) hR.ne']
      exact Metric.closedBall_subset_ball hRρ)).diffContOnCl
  obtain ⟨M, hM⟩ := isCompact_sphere (0 : ℂ) R |>.exists_bound_of_continuousOn
    (hH'.continuousOn_ball.mono Metric.sphere_subset_closedBall)
  have ht0 : 0 ≤ r / R := div_nonneg hr0 hR.le
  have ht1 : r / R < 1 := (div_lt_one hR).mpr hrR
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
    norm_taylorJetTerm_le hH' hM hrR hq j N n) ?_
  exact ((TauCeti.hasSum_descFactorial_geometric_tail N j (t := r / R)
    (by simpa [Real.norm_of_nonneg ht0] using ht1)).mul_left
    (M / R ^ j)).summable

/-- If `H` is continuous on the closed disc of radius `ρ`, holomorphic inside, and bounded by `M`
on its boundary sphere, then for `0 ≤ r < ρ`, `‖q‖ ≤ r`, the norm of the difference between its
`j`-th derivative and the `j`-th derivative of its Taylor polynomial with terms of degree `< N`
is bounded by the displayed binomial/descending-factorial sum. -/
theorem norm_iteratedDeriv_sub_taylorPolynomial_le {H : ℂ → ℂ} {ρ M r : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hrρ : r < ρ) {q : ℂ} (hq : ‖q‖ ≤ r)
    (j N : ℕ) :
    ‖iteratedDeriv j H q - iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
          iteratedDeriv n H 0 / n.factorial * z ^ n) q‖ ≤
      (M / ρ ^ j) * ∑ ℓ ∈ Finset.range (j + 1),
        j.choose ℓ * N.descFactorial ℓ * (j - ℓ).factorial *
          (r / ρ) ^ (N - ℓ) / (1 - r / ρ) ^ (j - ℓ + 1) := by
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hq
  have hρ : 0 < ρ := hr0.trans_lt hrρ
  have ht0 : 0 ≤ r / ρ := div_nonneg hr0 hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).mpr hrρ
  have hqball : q ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hq.trans_lt hrρ
  have htail := hasSum_iteratedDeriv_taylorRemainder hH.differentiableOn hqball j N
  simp only [sub_zero] at htail
  have hmajor := (TauCeti.hasSum_descFactorial_geometric_tail N j (t := r / ρ)
    (by simpa [Real.norm_of_nonneg ht0] using ht1)).mul_left
    (M / ρ ^ j)
  exact htail.norm_le_of_bounded hmajor fun n ↦
    norm_taylorJetTerm_le hH hM hrρ hq j N n

end

end Complex
