/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Geometric Taylor remainders on a smaller disc

Let `f : ℂ → E`, with `E` a complex Banach space, be holomorphic on the open disc `ball c ρ` and
continuous on its closure, and let `M` bound `‖f‖` on the circle `sphere c ρ`. Cauchy's estimate
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` bounds the Taylor coefficient
`aₙ = (n!)⁻¹ • iteratedDeriv n f c` by `M / ρ ^ n`, so on the smaller closed disc `‖z - c‖ ≤ r`,
`r < ρ`, the Taylor series `∑ (z - c) ^ n • aₙ` of `f` (which converges to `f` by
`Complex.hasSum_taylorSeries_on_ball`) has the geometric majorant `M t ^ n`, `t = r / ρ`.
Summing this majorant gives the explicit uniform remainder bound

`‖f z - ∑_{n < N} (z - c) ^ n • aₙ‖ ≤ M t ^ N / (1 - t)`,

valid for every `N`, including `N = 0` (`DiffContOnCl.norm_sub_taylorSeries_partialSum_le`).
These explicit constants, rather than the existential ones of
`HasFPowerSeriesOnBall.uniform_geometric_approx`, are what a certified numerical truncation of a
`q`-expansion consumes. The estimate differs from `HasFPowerSeriesOnBall.norm_sub_partialSum_le`,
which assumes a bound on the whole open disc and gives `(1 + N) M (‖z - c‖ / ρ) ^ N` through the
Schwarz lemma; here only the boundary circle is controlled, and the factor `1 + N` is replaced by
`1 / (1 - t)`.

The same argument applies to the termwise differentiated series `∑ n (z - c) ^ (n - 1) • aₙ`,
which converges to `deriv f z` on the open disc (`Complex.hasSum_deriv_taylorSeries_on_ball`) and
whose terms are bounded by `(M / ρ) n t ^ (n - 1)`. Summing that majorant bounds the remainder
after differentiating the first `N` terms by
`(M / ρ) (N t ^ (N - 1) / (1 - t) + t ^ N / (1 - t) ^ 2)`
(`DiffContOnCl.norm_deriv_sub_taylorSeries_partialSum_le`).

Consequently the Taylor partial sums converge uniformly on every closed disc `closedBall c r`
with `r < ρ` (`DiffContOnCl.tendstoUniformlyOn_taylorSeries_partialSum`), and both the Taylor
series and its differentiated series converge normally on every compact subset `K` of the open
disc: the series of suprema over `K` of the norms of their terms are summable
(`DiffContOnCl.summable_iSup_norm_taylorSeries_term`,
`DiffContOnCl.summable_iSup_norm_deriv_taylorSeries_term`).

## Main results

* `DiffContOnCl.norm_taylorSeries_term_le`, `DiffContOnCl.norm_deriv_taylorSeries_term_le`: the
  geometric majorants of the Taylor terms and of their derivatives.
* `Complex.hasSum_deriv_taylorSeries_on_ball`: the differentiated Taylor series sums to the
  derivative on the open disc.
* `DiffContOnCl.norm_sub_taylorSeries_partialSum_le`: the uniform geometric remainder.
* `DiffContOnCl.norm_deriv_sub_taylorSeries_partialSum_le`: the remainder of the differentiated
  series.

## References

* NIST Digital Library of Mathematical Functions, §1.9 (Cauchy's integral formula for
  derivatives, (1.9.31)) and §1.10(i) (Taylor's theorem for complex variables),
  https://dlmf.nist.gov/1.9 and https://dlmf.nist.gov/1.10.
-/

public section

open Filter Metric Finset
open scoped Nat Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {c z : ℂ} {ρ M r : ℝ}

/-- The termwise derivative of the Taylor series of a function holomorphic on an open disc sums
to its derivative: `∑ₙ (n!)⁻¹ • (n (z - c) ^ (n - 1)) • iteratedDeriv n f c = deriv f z` for
`z ∈ ball c r`. -/
theorem Complex.hasSum_deriv_taylorSeries_on_ball (hf : DifferentiableOn ℂ f (ball c r))
    (hz : z ∈ ball c r) :
    HasSum (fun n : ℕ ↦ (n ! : ℂ)⁻¹ • ((n : ℂ) * (z - c) ^ (n - 1)) • iteratedDeriv n f c)
      (deriv f z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, zero_smul, smul_zero, sub_zero]
  convert Complex.hasSum_taylorSeries_on_ball (hf.deriv isOpen_ball) hz using 2 with n
  rw [iteratedDeriv_succ', smul_smul, smul_smul, Nat.add_sub_cancel, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

namespace DiffContOnCl

/-- **Geometric majorant of the Taylor terms.** If `f` is holomorphic on `ball c ρ`, continuous on
its closure and bounded by `M` on `sphere c ρ`, then its `n`-th Taylor term at a point `z` with
`‖z - c‖ ≤ r` has norm at most `M (r / ρ) ^ n`. -/
theorem norm_taylorSeries_term_le (hf : DiffContOnCl ℂ f (ball c ρ)) (hρ : 0 < ρ)
    (hM : ∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) (n : ℕ) (hz : ‖z - c‖ ≤ r) :
    ‖(n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c‖ ≤ M * (r / ρ) ^ n := by
  have hD := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hf hM
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  calc ‖(n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c‖
      = (n ! : ℝ)⁻¹ * (‖z - c‖ ^ n * ‖iteratedDeriv n f c‖) := by
        simp [norm_smul, norm_pow]
    _ ≤ (n ! : ℝ)⁻¹ * (r ^ n * (n ! * M / ρ ^ n)) := by gcongr
    _ = M * (r / ρ) ^ n := by
        rw [div_pow]
        field_simp

/-- **Geometric majorant of the differentiated Taylor terms.** Under the hypotheses of
`DiffContOnCl.norm_taylorSeries_term_le`, the derivative `(n!)⁻¹ • (n (z - c) ^ (n - 1)) • f⁽ⁿ⁾(c)`
of the `n`-th Taylor term has norm at most `(M / ρ) n (r / ρ) ^ (n - 1)` when `‖z - c‖ ≤ r`. -/
theorem norm_deriv_taylorSeries_term_le (hf : DiffContOnCl ℂ f (ball c ρ)) (hρ : 0 < ρ)
    (hM : ∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) (n : ℕ) (hz : ‖z - c‖ ≤ r) :
    ‖(n ! : ℂ)⁻¹ • ((n : ℂ) * (z - c) ^ (n - 1)) • iteratedDeriv n f c‖ ≤
      M / ρ * (n * (r / ρ) ^ (n - 1)) := by
  rcases n with _ | n
  · simp
  have hD := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n + 1) hρ hf hM
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  calc ‖((n + 1)! : ℂ)⁻¹ • (((n + 1 : ℕ) : ℂ) * (z - c) ^ (n + 1 - 1)) •
        iteratedDeriv (n + 1) f c‖
      = ((n + 1)! : ℝ)⁻¹ * ((n + 1) * ‖z - c‖ ^ n * ‖iteratedDeriv (n + 1) f c‖) := by
        rw [norm_smul, norm_smul, norm_mul, norm_pow, norm_inv, Nat.add_sub_cancel]
        simp only [Complex.norm_natCast]
        push_cast
        ring
    _ ≤ ((n + 1)! : ℝ)⁻¹ * ((n + 1) * r ^ n * ((n + 1)! * M / ρ ^ (n + 1))) := by gcongr
    _ = M / ρ * (((n + 1 : ℕ) : ℝ) * (r / ρ) ^ (n + 1 - 1)) := by
        rw [Nat.add_sub_cancel, pow_succ, div_pow]
        push_cast
        field_simp

/-- **Uniform geometric Taylor remainder.** If `f` is holomorphic on `ball c ρ`, continuous on its
closure and bounded by `M` on `sphere c ρ`, then for `r < ρ`, every `N` (including `N = 0`) and
every `z` with `‖z - c‖ ≤ r`,
`‖f z - ∑_{n < N} (n!)⁻¹ • (z - c) ^ n • f⁽ⁿ⁾(c)‖ ≤ M (r / ρ) ^ N / (1 - r / ρ)`. -/
theorem norm_sub_taylorSeries_partialSum_le (hf : DiffContOnCl ℂ f (ball c ρ)) (hρ : 0 < ρ)
    (hM : ∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) (hrρ : r < ρ) (N : ℕ) (hz : ‖z - c‖ ≤ r) :
    ‖f z - ∑ n ∈ range N, (n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c‖ ≤
      M * (r / ρ) ^ N / (1 - r / ρ) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  have hzb : z ∈ ball c ρ := mem_ball_iff_norm.2 (hz.trans_lt hrρ)
  have hs := (hasSum_nat_add_iff' N).2
    (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hzb)
  have hg : HasSum (fun n : ℕ ↦ M * (r / ρ) ^ (n + N)) (M * (r / ρ) ^ N / (1 - r / ρ)) := by
    convert (hasSum_geometric_of_lt_one ht0 ht1).mul_left (M * (r / ρ) ^ N) using 1
    · ext n
      ring
    · ring
  exact hs.norm_le_of_bounded hg fun n ↦ hf.norm_taylorSeries_term_le hρ hM (n + N) hz

/-- The closed form
`∑ₖ (k + N + 1) t ^ (k + N) = (N + 1) t ^ N / (1 - t) + t ^ (N + 1) / (1 - t) ^ 2`
of the differentiated geometric tail, for `0 ≤ t < 1`. -/
private theorem hasSum_add_succ_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + (N + 1) : ℕ) : ℝ) * t ^ (k + (N + 1) - 1))
      ((N + 1) * t ^ N / (1 - t) + t ^ (N + 1) / (1 - t) ^ 2) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  convert ((hasSum_geometric_of_lt_one ht0 ht1).mul_left ((N + 1) * t ^ N)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (t ^ N)) using 1
  · ext k
    rw [show k + (N + 1) - 1 = k + N by omega]
    push_cast
    ring
  · ring

/-- **Remainder of the differentiated Taylor series.** Under the hypotheses of
`DiffContOnCl.norm_sub_taylorSeries_partialSum_le`, after differentiating the first `N` Taylor
terms the remainder of the derivative satisfies, for `‖z - c‖ ≤ r` and `t = r / ρ`,
`‖f' z - ∑_{n < N} (n!)⁻¹ • (n (z - c) ^ (n - 1)) • f⁽ⁿ⁾(c)‖ ≤
(M / ρ) (N t ^ (N - 1) / (1 - t) + t ^ N / (1 - t) ^ 2)`.
For `N = 0` the truncated subtraction `N - 1 = 0` makes the first summand vanish, leaving the
bound `(M / ρ) / (1 - t) ^ 2` on `‖f' z‖`. -/
theorem norm_deriv_sub_taylorSeries_partialSum_le (hf : DiffContOnCl ℂ f (ball c ρ))
    (hρ : 0 < ρ) (hM : ∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) (hrρ : r < ρ) (N : ℕ) (hz : ‖z - c‖ ≤ r) :
    ‖deriv f z -
        ∑ n ∈ range N, (n ! : ℂ)⁻¹ • ((n : ℂ) * (z - c) ^ (n - 1)) • iteratedDeriv n f c‖ ≤
      M / ρ * (N * (r / ρ) ^ (N - 1) / (1 - r / ρ) + (r / ρ) ^ N / (1 - r / ρ) ^ 2) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  have hzb : z ∈ ball c ρ := mem_ball_iff_norm.2 (hz.trans_lt hrρ)
  have hs := Complex.hasSum_deriv_taylorSeries_on_ball hf.differentiableOn hzb
  have key (K : ℕ) := ((hasSum_nat_add_iff' (K + 1)).2 hs).norm_le_of_bounded
    ((hasSum_add_succ_mul_pow ht0 ht1 K).mul_left (M / ρ))
    fun k ↦ hf.norm_deriv_taylorSeries_term_le hρ hM (k + (K + 1)) hz
  rcases N with _ | K
  · -- The differentiated constant term vanishes, so the case `N = 0` is the case `N = 1`.
    convert key 0 using 1
    · simp
    · have : 1 - r / ρ ≠ 0 := (sub_pos.2 ht1).ne'
      generalize r / ρ = t at this ⊢
      field_simp
      ring
  · simpa using key K

omit [CompleteSpace E] in
/-- For a compact subset `K` of the open disc there is a smaller closed disc containing `K`, and a
nonnegative bound for `f` on the boundary circle. -/
private theorem exists_bound_closedBall_of_isCompact (hf : DiffContOnCl ℂ f (ball c ρ))
    {K : Set ℂ} (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) (hne : K.Nonempty) :
    ∃ M r : ℝ, 0 < ρ ∧ 0 ≤ M ∧ (∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) ∧ 0 ≤ r ∧ r < ρ ∧
      K ⊆ closedBall c r := by
  obtain ⟨r, hrρ, hKr⟩ := exists_lt_subset_ball hK.isClosed hKρ
  obtain ⟨w, hw⟩ := hne
  have hr : 0 < r := pos_of_mem_ball (hKr hw)
  obtain ⟨M, hM⟩ := (isCompact_sphere c ρ).exists_bound_of_continuousOn
    (hf.continuousOn_ball.mono sphere_subset_closedBall)
  exact ⟨max M 0, r, hr.trans hrρ, le_max_right _ _, fun w hw ↦ (hM w hw).trans (le_max_left _ _),
    hr.le, hrρ, hKr.trans ball_subset_closedBall⟩

/-- **Normal convergence of the Taylor series on compact sets.** If `f` is holomorphic on
`ball c ρ` and continuous on its closure, then for every compact `K ⊆ ball c ρ` the series of
suprema over `K` of the norms of the Taylor terms of `f` at `c` is summable. -/
theorem summable_iSup_norm_taylorSeries_term (hf : DiffContOnCl ℂ f (ball c ρ)) {K : Set ℂ}
    (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) :
    Summable fun n : ℕ ↦ ⨆ z : K, ‖(n ! : ℂ)⁻¹ • ((z : ℂ) - c) ^ n • iteratedDeriv n f c‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨M, r, hρ, hM0, hM, hr, hrρ, hKr⟩ := exists_bound_closedBall_of_isCompact hf hK hKρ hne
  have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  refine ((summable_geometric_of_lt_one ht0 ht1).mul_left M).of_nonneg_of_le
    (fun n ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun n ↦ Real.iSup_le (fun z ↦ ?_)
      (by positivity)
  exact hf.norm_taylorSeries_term_le hρ hM n (mem_closedBall_iff_norm.1 (hKr z.property))

/-- **Normal convergence of the differentiated Taylor series on compact sets.** If `f` is
holomorphic on `ball c ρ` and continuous on its closure, then for every compact `K ⊆ ball c ρ` the
series of suprema over `K` of the norms of the termwise derivatives
`(n!)⁻¹ • (n (z - c) ^ (n - 1)) • f⁽ⁿ⁾(c)` of the Taylor terms is summable. -/
theorem summable_iSup_norm_deriv_taylorSeries_term (hf : DiffContOnCl ℂ f (ball c ρ))
    {K : Set ℂ} (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) :
    Summable fun n : ℕ ↦
      ⨆ z : K, ‖(n ! : ℂ)⁻¹ • ((n : ℂ) * ((z : ℂ) - c) ^ (n - 1)) • iteratedDeriv n f c‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨M, r, hρ, hM0, hM, hr, hrρ, hKr⟩ := exists_bound_closedBall_of_isCompact hf hK hKρ hne
  have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  have hsum : Summable fun n : ℕ ↦ M / ρ * (n * (r / ρ) ^ (n - 1)) := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * (r / ρ) ^ n :=
      ((summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg ht0])).add
        (summable_geometric_of_lt_one ht0 ht1)).congr fun n ↦ by ring
    refine ((summable_nat_add_iff 1).1 ?_).mul_left (M / ρ)
    simpa using h1
  refine hsum.of_nonneg_of_le (fun n ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    fun n ↦ Real.iSup_le (fun z ↦ ?_) (by positivity)
  exact hf.norm_deriv_taylorSeries_term_le hρ hM n (mem_closedBall_iff_norm.1 (hKr z.property))

/-- **Uniform convergence of the Taylor partial sums.** If `f` is holomorphic on `ball c ρ` and
continuous on its closure, then its Taylor partial sums at `c` converge to `f` uniformly on every
closed disc `closedBall c r` with `r < ρ`, at the geometric rate of
`DiffContOnCl.norm_sub_taylorSeries_partialSum_le`. -/
theorem tendstoUniformlyOn_taylorSeries_partialSum (hf : DiffContOnCl ℂ f (ball c ρ))
    (hrρ : r < ρ) :
    TendstoUniformlyOn (fun N z ↦ ∑ n ∈ range N, (n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c)
      f atTop (closedBall c r) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  have hρ : 0 < ρ := hr.trans_lt hrρ
  obtain ⟨M, hM⟩ := (isCompact_sphere c ρ).exists_bound_of_continuousOn
    (hf.continuousOn_ball.mono sphere_subset_closedBall)
  have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  have hlim : Tendsto (fun N : ℕ ↦ M * (r / ρ) ^ N / (1 - r / ρ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).const_mul M).div_const
      (1 - r / ρ)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN z hz
  rw [dist_eq_norm]
  exact (hf.norm_sub_taylorSeries_partialSum_le hρ hM hrρ N (mem_closedBall_iff_norm.1 hz)).trans_lt
    hN

end DiffContOnCl
