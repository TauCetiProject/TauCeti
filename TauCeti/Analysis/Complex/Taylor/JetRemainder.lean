/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Taylor.Basic
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Calculus.IteratedDeriv.Polynomial
import TauCeti.Analysis.SpecificLimits.DescFactorialGeometric

/-!
# Higher Taylor-jet remainder bounds

For a complex Banach-space-valued holomorphic function, differentiating the finite Taylor
polynomial gives an exact tail
for the `j`-th Taylor error. For a function continuous on the closed disc about `c` and bounded
by `M` on its boundary, a Cauchy coefficient estimate bounds this error at `‖q - c‖ ≤ r < ρ`
by a finite binomial/descending-factorial sum. These results include all `j` and `N`, including
`j > N`, and retain the convention `0 ^ 0 = 1`. Absolute summability is asserted pointwise.

The main endpoints are `Complex.hasSum_iteratedDeriv_taylorRemainder`,
`DifferentiableOn.summable_norm_iteratedDeriv_taylorRemainder`, and
`DiffContOnCl.norm_iteratedDeriv_sub_iteratedDeriv_taylorSeries_partialSum_le`.
-/

public section

open scoped BigOperators Nat

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {H : ℂ → E} {c q : ℂ} {ρ M r : ℝ}

/-- The Taylor-jet error is exactly the tail of the differentiated Taylor series. -/
theorem hasSum_iteratedDeriv_taylorRemainder
    (hH : DifferentiableOn ℂ H (Metric.ball c ρ)) (hq : q ∈ Metric.ball c ρ) (j N : ℕ) :
    HasSum
      (fun n : ℕ ↦ ((n + N)! : ℂ)⁻¹ •
        (((n + N).descFactorial j : ℂ) * (q - c) ^ (n + N - j)) • iteratedDeriv (n + N) H c)
      (iteratedDeriv j H q - iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
          (z - c) ^ n • ((n ! : ℂ)⁻¹ • iteratedDeriv n H c)) q) := by
  rw [TauCeti.iteratedDeriv_sum_range_pow_sub_smul]
  simpa only [smul_comm _ ((_ : ℂ)⁻¹)] using
    (hasSum_nat_add_iff' N).mpr (hasSum_iteratedDeriv_taylorSeries_on_ball hH hq j)

/-- Cauchy's estimate majorizes each differentiated Taylor term at `‖q - c‖ ≤ r` by
`(M / ρ ^ j) (n.descFactorial j) (r / ρ) ^ (n - j)`. -/
theorem _root_.DiffContOnCl.norm_iteratedDeriv_taylorSeries_term_le
    (hH : DiffContOnCl ℂ H (Metric.ball c ρ)) (hρ : 0 < ρ)
    (hM : ∀ z ∈ Metric.sphere c ρ, ‖H z‖ ≤ M) (n j : ℕ) (hq : ‖q - c‖ ≤ r) :
    ‖(n ! : ℂ)⁻¹ • ((n.descFactorial j : ℂ) * (q - c) ^ (n - j)) • iteratedDeriv n H c‖ ≤
      (M / ρ ^ j) * ((n.descFactorial j : ℝ) * (r / ρ) ^ (n - j)) := by
  by_cases hn : j ≤ n
  · have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hH hM
    have hr : 0 ≤ r := (norm_nonneg (q - c)).trans hq
    have hpow : ρ ^ n = ρ ^ j * ρ ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    calc
      _ = ((n ! : ℝ)⁻¹ * ((n.descFactorial j : ℝ) * ‖q - c‖ ^ (n - j))) *
          ‖iteratedDeriv n H c‖ := by
          simp only [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, mul_assoc]
      _ ≤ ((n ! : ℝ)⁻¹ * ((n.descFactorial j : ℝ) * r ^ (n - j))) *
          ((n ! : ℝ) * M / ρ ^ n) := by gcongr
      _ = _ := by
        rw [hpow, div_pow]
        field_simp
  · simp [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hn)]

/-- At each point of the disc, the differentiated Taylor tail is absolutely summable. -/
theorem _root_.DifferentiableOn.summable_norm_iteratedDeriv_taylorRemainder
    (hH : DifferentiableOn ℂ H (Metric.ball c ρ)) (hq : q ∈ Metric.ball c ρ) (j N : ℕ) :
    Summable (fun n : ℕ ↦ ‖((n + N)! : ℂ)⁻¹ •
      (((n + N).descFactorial j : ℂ) * (q - c) ^ (n + N - j)) • iteratedDeriv (n + N) H c‖) := by
  obtain ⟨R, hqR, hRρ⟩ := exists_between (mem_ball_iff_norm.mp hq)
  have hR : 0 < R := (norm_nonneg (q - c)).trans_lt hqR
  have hH' := hH.diffContOnCl_ball (Metric.closedBall_subset_ball hRρ)
  obtain ⟨M, hM⟩ := isCompact_sphere c R |>.exists_bound_of_continuousOn
    (hH'.continuousOn_ball.mono Metric.sphere_subset_closedBall)
  have ht0 : 0 ≤ ‖q - c‖ / R := div_nonneg (norm_nonneg _) hR.le
  have ht1 : ‖q - c‖ / R < 1 := (div_lt_one hR).mpr hqR
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
    hH'.norm_iteratedDeriv_taylorSeries_term_le hR hM (n + N) j le_rfl) ?_
  exact ((TauCeti.hasSum_descFactorial_mul_geometric_tail_of_norm_lt_one N j (t := ‖q - c‖ / R)
    (by simpa [Real.norm_of_nonneg ht0] using ht1)).mul_left
    (M / R ^ j)).summable

/-- If `H` is continuous on the closed disc about `c` of radius `ρ`, holomorphic inside, and bounded
by `M` on the boundary, then at `‖q - c‖ ≤ r < ρ` the norm of the differentiated Taylor error
for the first `N` terms is bounded by the displayed binomial/descending-factorial sum. -/
theorem _root_.DiffContOnCl.norm_iteratedDeriv_sub_iteratedDeriv_taylorSeries_partialSum_le
    (hH : DiffContOnCl ℂ H (Metric.ball c ρ))
    (hM : ∀ z ∈ Metric.sphere c ρ, ‖H z‖ ≤ M) (hrρ : r < ρ) (hq : ‖q - c‖ ≤ r) (j N : ℕ) :
    ‖iteratedDeriv j H q - iteratedDeriv j
        (fun z : ℂ ↦ ∑ n ∈ Finset.range N, (z - c) ^ n • ((n ! : ℂ)⁻¹ • iteratedDeriv n H c)) q‖ ≤
      (M / ρ ^ j) * ∑ ℓ ∈ Finset.range (j + 1),
        j.choose ℓ * N.descFactorial ℓ * (j - ℓ).factorial *
          (r / ρ) ^ (N - ℓ) / (1 - r / ρ) ^ (j - ℓ + 1) := by
  have hr0 : 0 ≤ r := (norm_nonneg (q - c)).trans hq
  have hρ : 0 < ρ := hr0.trans_lt hrρ
  have ht0 : 0 ≤ r / ρ := div_nonneg hr0 hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).mpr hrρ
  have hqball : q ∈ Metric.ball c ρ := mem_ball_iff_norm.mpr (hq.trans_lt hrρ)
  have htail := hasSum_iteratedDeriv_taylorRemainder hH.differentiableOn hqball j N
  have hmajor := (TauCeti.hasSum_descFactorial_mul_geometric_tail_of_norm_lt_one N j (t := r / ρ)
    (by simpa [Real.norm_of_nonneg ht0] using ht1)).mul_left
    (M / ρ ^ j)
  exact htail.norm_le_of_bounded hmajor fun n ↦
    hH.norm_iteratedDeriv_taylorSeries_term_le hρ hM (n + N) j hq

end Complex
