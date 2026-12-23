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
for the `j`-th Taylor error. For a function continuous on the closed disc about `c` and bounded
by `M` on its boundary, a Cauchy coefficient estimate bounds this error at `‖q - c‖ ≤ r < ρ`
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
  have hd := (hH.contDiffOn (n := ⊤) Metric.isOpen_ball).differentiableOn_iteratedDeriv
    (m := j) (by simp) Metric.isOpen_ball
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
    rw [← (add_left_injective j).hasSum_iff (fun n hn ↦ by
      have hnj : n < j := lt_of_not_ge fun h ↦ hn ⟨n - j, Nat.sub_add_cancel h⟩
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hnj])]
    convert hasSum_iteratedDeriv_taylorSeries hH j hq using 1
    · funext n
      simp only [Function.comp_apply, Nat.add_sub_cancel]
      have hfac : (n + j).factorial = n.factorial * (n + j).descFactorial j := by
        simpa [Nat.add_sub_cancel] using
          (Nat.factorial_mul_descFactorial (Nat.le_add_left j n)).symm
      rw [hfac]
      push_cast
      field_simp
  rw [iteratedDeriv_taylorPolynomial]
  exact (hasSum_nat_add_iff' N).mpr hs

private lemma norm_taylorJetTerm_le {H : ℂ → ℂ} {c : ℂ} {ρ M r : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball c ρ))
    (hM : ∀ z ∈ Metric.sphere c ρ, ‖H z‖ ≤ M)
    (hρ : 0 < ρ) {q : ℂ} (hq : ‖q - c‖ ≤ r)
    (j N : ℕ) (n : ℕ) :
    ‖(((n + N).descFactorial j : ℕ) : ℂ) *
        (iteratedDeriv (n + N) H c / (n + N).factorial) * (q - c) ^ (n + N - j)‖ ≤
      (M / ρ ^ j) * (((n + N).descFactorial j : ℝ) *
        (r / ρ) ^ (n + N - j)) := by
  by_cases hn : j ≤ n + N
  · have hM0 : 0 ≤ M := by
      obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := c)).mpr hρ.le
      exact (norm_nonneg (H z)).trans (hM z hz)
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (n + N) hρ hH hM
    have hfac : (0 : ℝ) < (n + N).factorial := Nat.cast_pos.mpr (n + N).factorial_pos
    have hpow : ρ ^ (n + N) = ρ ^ j * ρ ^ (n + N - j) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      _ = ((n + N).descFactorial j : ℝ) *
            (‖iteratedDeriv (n + N) H c‖ / (n + N).factorial) *
              ‖q - c‖ ^ (n + N - j) := by simp [norm_pow]
      _ ≤ ((n + N).descFactorial j : ℝ) *
            (((n + N).factorial * M / ρ ^ (n + N)) / (n + N).factorial) *
              r ^ (n + N - j) := by gcongr
      _ = (M / ρ ^ j) * ((n + N).descFactorial j : ℝ) *
            (r / ρ) ^ (n + N - j) := by
              rw [hpow, div_pow]
              field_simp [hρ.ne', hfac.ne']
      _ = _ := by ring
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hn)]

/-- At each point of the disc, the differentiated Taylor tail is absolutely summable. -/
theorem summable_norm_iteratedDeriv_taylorRemainder {H : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball c ρ)) {q : ℂ} (hq : q ∈ Metric.ball c ρ)
    (j N : ℕ) :
    Summable (fun n : ℕ ↦ ‖(((n + N).descFactorial j : ℕ) : ℂ) *
      (iteratedDeriv (n + N) H c / (n + N).factorial) * (q - c) ^ (n + N - j)‖) := by
  obtain ⟨R, hqR, hRρ⟩ := exists_between (mem_ball_iff_norm.mp hq)
  have hR : 0 < R := (norm_nonneg (q - c)).trans_lt hqR
  have hH' : DiffContOnCl ℂ H (Metric.ball c R) :=
    (hH.mono (by
      rw [closure_ball c hR.ne']
      exact Metric.closedBall_subset_ball hRρ)).diffContOnCl
  obtain ⟨M, hM⟩ := isCompact_sphere c R |>.exists_bound_of_continuousOn
    (hH'.continuousOn_ball.mono Metric.sphere_subset_closedBall)
  have ht0 : 0 ≤ ‖q - c‖ / R := div_nonneg (norm_nonneg _) hR.le
  have ht1 : ‖q - c‖ / R < 1 := (div_lt_one hR).mpr hqR
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
    norm_taylorJetTerm_le hH' hM hR le_rfl j N n) ?_
  exact ((TauCeti.hasSum_descFactorial_geometric_tail N j (t := ‖q - c‖ / R)
    (by simpa [Real.norm_of_nonneg ht0] using ht1)).mul_left
    (M / R ^ j)).summable

/-- If `H` is continuous on the closed disc about `c` of radius `ρ`, holomorphic inside, and bounded
by `M` on the boundary, then at `‖q - c‖ ≤ r < ρ` the norm of the differentiated Taylor error
for the first `N` terms is bounded by the displayed binomial/descending-factorial sum. -/
theorem norm_iteratedDeriv_sub_taylorPolynomial_le {H : ℂ → ℂ} {c : ℂ} {ρ M r : ℝ}
    (hH : DiffContOnCl ℂ H (Metric.ball c ρ))
    (hM : ∀ z ∈ Metric.sphere c ρ, ‖H z‖ ≤ M)
    (hrρ : r < ρ) {q : ℂ} (hq : ‖q - c‖ ≤ r)
    (j N : ℕ) :
    ‖iteratedDeriv j H q - iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
          iteratedDeriv n H c / n.factorial * (z - c) ^ n) q‖ ≤
      (M / ρ ^ j) * ∑ ℓ ∈ Finset.range (j + 1),
        j.choose ℓ * N.descFactorial ℓ * (j - ℓ).factorial *
          (r / ρ) ^ (N - ℓ) / (1 - r / ρ) ^ (j - ℓ + 1) := by
  have hr0 : 0 ≤ r := (norm_nonneg (q - c)).trans hq
  have hρ : 0 < ρ := hr0.trans_lt hrρ
  have ht0 : 0 ≤ r / ρ := div_nonneg hr0 hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).mpr hrρ
  have hqball : q ∈ Metric.ball c ρ := mem_ball_iff_norm.mpr (hq.trans_lt hrρ)
  have htail := hasSum_iteratedDeriv_taylorRemainder hH.differentiableOn hqball j N
  have hmajor := (TauCeti.hasSum_descFactorial_geometric_tail N j (t := r / ρ)
    (by simpa [Real.norm_of_nonneg ht0] using ht1)).mul_left
    (M / ρ ^ j)
  exact htail.norm_le_of_bounded hmajor fun n ↦
    norm_taylorJetTerm_le hH hM hρ hq j N n

end

end Complex
