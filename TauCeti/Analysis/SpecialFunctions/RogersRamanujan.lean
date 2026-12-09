/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer.Bounds
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Algebra.Ring.QPochhammer.Order

/-!
# Normal convergence of the Rogers–Ramanujan series

The series with terms `q^(n² + l*n) / (q;q)_n` converge absolutely for `‖q‖ < 1` and
uniformly on every smaller closed disc. The cases `l = 0` and `l = 1` are the two
Rogers–Ramanujan series. The same estimate applies to every natural shift `l`.

On a disc of radius `r < 1`, a summable majorant is `r^n / (r;r)_n`: the quadratic
numerator is at most the geometric numerator, and the reverse triangle inequality
compares each denominator factor with its real counterpart. Thus no lower bound for
the infinite Euler product is needed. Over the complex numbers the sums are holomorphic
on the open unit disc. These convergence results allow analytic limits of finite
identities; they do not identify the sums with their product expressions.

## References

* George Gasper, *Lecture notes for an introductory minicourse on q-series* (1995),
  equations (4.2.11)–(4.2.12), for the two Rogers–Ramanujan series.
-/

public section

open Filter Metric
open scoped Topology

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜]

/-- On a closed disc inside the unit disc, the shifted Rogers–Ramanujan terms are
bounded by the summable real Euler majorant `r^n / (r;r)_n`. -/
theorem norm_pow_sq_add_mul_div_qPochhammer_le {q : 𝕜} {r : ℝ}
    (hq : ‖q‖ ≤ r) (hr : r < 1) (l n : ℕ) :
    ‖q ^ (n ^ 2 + l * n) / qPochhammer q q n‖ ≤ r ^ n / qPochhammer r r n := by
  have hr₀ : 0 ≤ r := (norm_nonneg q).trans hq
  have hden := qPochhammer_le_norm_of_norm_le hq hr.le hq hr.le n
  have hpos := qPochhammer_pos hr₀ hr hr₀ hr.le n
  rw [norm_div, norm_pow]
  apply div_le_div₀ (by positivity) ?_ hpos hden
  exact (pow_le_pow_left₀ (norm_nonneg q) hq _).trans
    (pow_le_pow_of_le_one hr₀ hr.le (by nlinarith : n ≤ n ^ 2 + l * n))

/-- The two Rogers–Ramanujan series (`l = 0, 1`), and all natural shifts of their
quadratic exponent, are absolutely convergent throughout the open unit disc. -/
theorem summable_norm_pow_sq_add_mul_div_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) (l : ℕ) :
    Summable fun n : ℕ ↦ ‖q ^ (n ^ 2 + l * n) / qPochhammer q q n‖ := by
  have hr : ‖‖q‖‖ < 1 := by simpa using hq
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_pow_sq_add_mul_div_qPochhammer_le le_rfl hq l n)
    (summable_norm_pow_div_qPochhammer hr hr).of_norm

variable [CompleteSpace 𝕜]

/-- The Rogers–Ramanujan series and their natural shifts converge uniformly on every
closed disc of radius less than one, including discs containing `q = 0`. -/
theorem hasSumUniformlyOn_pow_sq_add_mul_div_qPochhammer {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r < 1) (l : ℕ) :
    HasSumUniformlyOn (fun (n : ℕ) (q : 𝕜) ↦ q ^ (n ^ 2 + l * n) / qPochhammer q q n)
      (fun q ↦ ∑' n : ℕ, q ^ (n ^ 2 + l * n) / qPochhammer q q n) (closedBall 0 r) := by
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr₀]
  apply HasSumUniformlyOn.of_norm_le_summable
    (summable_norm_pow_div_qPochhammer hr' hr').of_norm
  intro n q hq
  exact norm_pow_sq_add_mul_div_qPochhammer_le (mem_closedBall_zero_iff.mp hq) hr l n

/-- The shifted Rogers–Ramanujan series converge locally uniformly on the
open unit disc. -/
theorem hasSumLocallyUniformlyOn_pow_sq_add_mul_div_qPochhammer (l : ℕ) :
    HasSumLocallyUniformlyOn
      (fun (n : ℕ) (q : 𝕜) ↦ q ^ (n ^ 2 + l * n) / qPochhammer q q n)
      (fun q ↦ ∑' n : ℕ, q ^ (n ^ 2 + l * n) / qPochhammer q q n) (ball 0 1) := by
  apply hasSumLocallyUniformlyOn_of_of_forall_exists_nhds
  intro q hq
  obtain ⟨r, hqr, hr⟩ := exists_between (mem_ball_zero_iff.mp hq)
  refine ⟨closedBall 0 r, nhdsWithin_le_nhds
    (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hqr)), ?_⟩
  exact hasSumUniformlyOn_pow_sq_add_mul_div_qPochhammer
    ((norm_nonneg q).trans hqr.le) hr l

private theorem differentiableOn_term (l n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ q ^ (n ^ 2 + l * n) / qPochhammer q q n) (ball 0 1) := by
  have hden : Differentiable ℂ (fun q : ℂ ↦ qPochhammer q q n) := by
    simp only [qPochhammer_def]
    fun_prop
  exact (differentiableOn_id.pow _).div hden.differentiableOn fun q hq ↦
    qPochhammer_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hq)
      (mem_ball_zero_iff.mp hq).le n

/-- Each shifted Rogers–Ramanujan sum is holomorphic on the complex open unit disc. -/
theorem differentiableOn_tsum_pow_sq_add_mul_div_qPochhammer (l : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ,
      q ^ (n ^ 2 + l * n) / qPochhammer q q n) (ball 0 1) := by
  apply (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (hasSumLocallyUniformlyOn_pow_sq_add_mul_div_qPochhammer l)).differentiableOn
      (.of_forall fun s ↦ DifferentiableOn.fun_sum fun n _ ↦ differentiableOn_term l n)
      isOpen_ball

end TauCeti
