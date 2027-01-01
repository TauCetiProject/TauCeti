/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Analytic.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Calculus.IteratedDeriv.Polynomial
import TauCeti.Analysis.Complex.Taylor.JetRemainder
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.SpecificLimits.DescFactorialGeometric
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.PowerSeries.Trunc.Polynomial

/-!
# Geometric Taylor remainders on a smaller disc

Let `f : ℂ → E`, with `E` a complex Banach space, be holomorphic on the open disc `ball c ρ` and
continuous on its closure, and let `M` bound `‖f‖` on the circle `sphere c ρ`. Cauchy's estimate
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` bounds the Taylor coefficient
`aₙ = (n!)⁻¹ • iteratedDeriv n f c` by `M / ρ ^ n`, so on the smaller closed disc `‖z - c‖ ≤ r`,
`r < ρ`, the Taylor series `∑ (z - c) ^ n • aₙ` of `f` (which converges to `f` by
`Complex.hasSum_taylorSeries_on_ball`) has the geometric majorant `M t ^ n`, `t = r / ρ`.
Specializing the all-orders estimate in `Taylor/JetRemainder` gives the explicit uniform
remainder bound

`‖f z - ∑_{n < N} (z - c) ^ n • aₙ‖ ≤ M t ^ N / (1 - t)`,

valid for every `N`, including `N = 0` (`DiffContOnCl.norm_sub_taylorSeries_partialSum_le`).
These explicit constants, rather than the existential ones of
`HasFPowerSeriesOnBall.uniform_geometric_approx`, are what a certified numerical truncation of a
`q`-expansion consumes. The estimate differs from
`HasFPowerSeriesOnBall.norm_add_sub_partialSum_le` (in
`TauCeti.Analysis.Complex.PowerSeries.TaylorRemainder`), which assumes a bound `M` on the whole
open disc `ball x R` and gives
`‖f (x + z) - p.partialSum T z‖ ≤ (1 + T) M (‖z‖ / R) ^ T` through the Schwarz lemma; here only the
boundary circle is controlled, and the factor `1 + T` is replaced by `1 / (1 - t)`.

The same geometric bounds, with the same constants, are proved for the Cauchy power series
`cauchyPowerSeries f c ρ` of a function bounded on the circle in
`TauCeti.Analysis.Complex.Parameter.Series` (`TauCeti.norm_cauchyPowerSeries_apply_le_of_bound`,
`TauCeti.norm_cauchyPowerSeries_partialSum_sub_integral_le`,
`TauCeti.tendstoUniformlyOn_cauchyPowerSeries`). The statements here are in terms of the iterated
derivatives `iteratedDeriv n f c` and of `f` itself, which is the form the termwise
differentiated series below and the `q`-expansions consuming these bounds need.

The same argument applies to the termwise differentiated series `∑ n (z - c) ^ (n - 1) • aₙ`,
which converges to `deriv f z` on the open disc (`Complex.hasSum_deriv_taylorSeries_on_ball`) and
whose terms are bounded by `(M / ρ) n t ^ (n - 1)`. Summing that majorant bounds the remainder
after differentiating the first `N` terms by
`(M / ρ) (N t ^ (N - 1) / (1 - t) + t ^ N / (1 - t) ^ 2)`
(`DiffContOnCl.norm_deriv_sub_deriv_taylorSeries_partialSum_le`).

Consequently, for `f` merely holomorphic on the open disc `ball c ρ`, the Taylor partial sums
converge uniformly on every closed disc `closedBall c r` with `r < ρ`
(`DifferentiableOn.tendstoUniformlyOn_taylorSeries_partialSum`), and both the Taylor series and its
differentiated series converge normally on every compact subset `K` of the open disc: the series
of suprema over `K` of the norms of their terms are summable
(`DifferentiableOn.summable_iSup_norm_iteratedDeriv_taylorSeries_term`, and in particular
`DifferentiableOn.summable_iSup_norm_taylorSeries_term` and
`DifferentiableOn.summable_iSup_norm_deriv_taylorSeries_term`).

## Main results

* `DiffContOnCl.norm_taylorSeries_term_le`, `DiffContOnCl.norm_deriv_taylorSeries_term_le`: the
  geometric majorants of the Taylor terms and of their derivatives.
* `DiffContOnCl.norm_sub_taylorSeries_partialSum_le`: the uniform geometric remainder.
* `DiffContOnCl.norm_deriv_sub_deriv_taylorSeries_partialSum_le`: the remainder of the
  differentiated series.
* `DifferentiableOn.tendstoUniformlyOn_taylorSeries_partialSum`,
  `DifferentiableOn.summable_iSup_norm_iteratedDeriv_taylorSeries_term`,
  `DifferentiableOn.summable_iSup_norm_taylorSeries_term`,
  `DifferentiableOn.summable_iSup_norm_deriv_taylorSeries_term`: uniform and normal convergence.
* `AnalyticOnNhd.tendstoUniformlyOn_eval_trunc_taylorSeries`: for `f` analytic on a closed disc,
  the truncations of `TauCeti.taylorSeries f c` converge to `f` uniformly on that disc.
* `AnalyticOnNhd.tendstoUniformlyOn_eval_trunc_mul`: convergence persists after multiplication
  by polynomials of bounded degree with converging coefficients.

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

namespace DiffContOnCl

/-- **Geometric majorant of the Taylor terms.** If `f` is holomorphic on `ball c ρ`, continuous on
its closure and bounded by `M` on `sphere c ρ`, then its `n`-th Taylor term at a point `z` with
`‖z - c‖ ≤ r` has norm at most `M (r / ρ) ^ n`. -/
theorem norm_taylorSeries_term_le (hf : DiffContOnCl ℂ f (ball c ρ)) (hρ : 0 < ρ)
    (hM : ∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) (n : ℕ) (hz : ‖z - c‖ ≤ r) :
    ‖(n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c‖ ≤ M * (r / ρ) ^ n := by
  simpa using hf.norm_iteratedDeriv_taylorSeries_term_le hρ hM n 0 hz

/-- **Geometric majorant of the differentiated Taylor terms.** Under the hypotheses of
`DiffContOnCl.norm_taylorSeries_term_le`, the derivative `(n!)⁻¹ • (n (z - c) ^ (n - 1)) • f⁽ⁿ⁾(c)`
of the `n`-th Taylor term has norm at most `(M / ρ) n (r / ρ) ^ (n - 1)` when `‖z - c‖ ≤ r`. -/
theorem norm_deriv_taylorSeries_term_le (hf : DiffContOnCl ℂ f (ball c ρ)) (hρ : 0 < ρ)
    (hM : ∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) (n : ℕ) (hz : ‖z - c‖ ≤ r) :
    ‖(n ! : ℂ)⁻¹ • ((n : ℂ) * (z - c) ^ (n - 1)) • iteratedDeriv n f c‖ ≤
      M / ρ * (n * (r / ρ) ^ (n - 1)) := by
  simpa only [Nat.descFactorial_one, pow_one] using
    hf.norm_iteratedDeriv_taylorSeries_term_le hρ hM n 1 hz

/-- **Uniform geometric Taylor remainder.** If `f` is holomorphic on `ball c ρ`, continuous on its
closure and bounded by `M` on `sphere c ρ`, then for `r < ρ`, every `N` (including `N = 0`) and
every `z` with `‖z - c‖ ≤ r`,
`‖f z - ∑_{n < N} (n!)⁻¹ • (z - c) ^ n • f⁽ⁿ⁾(c)‖ ≤ M (r / ρ) ^ N / (1 - r / ρ)`. -/
theorem norm_sub_taylorSeries_partialSum_le (hf : DiffContOnCl ℂ f (ball c ρ))
    (hM : ∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) (hrρ : r < ρ) (N : ℕ) (hz : ‖z - c‖ ≤ r) :
    ‖f z - ∑ n ∈ range N, (n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c‖ ≤
      M * (r / ρ) ^ N / (1 - r / ρ) := by
  simpa [smul_comm ((_: ℂ) ^ _) ((_ : ℂ)⁻¹), mul_div_assoc] using
    hf.norm_iteratedDeriv_sub_iteratedDeriv_taylorSeries_partialSum_le hM hrρ hz 0 N

/-- **Remainder of the differentiated Taylor series.** Under the hypotheses of
`DiffContOnCl.norm_sub_taylorSeries_partialSum_le`, after differentiating the first `N` Taylor
terms the remainder of the derivative satisfies, for `‖z - c‖ ≤ r` and `t = r / ρ`,
`‖f' z - ∑_{n < N} (n!)⁻¹ • (n (z - c) ^ (n - 1)) • f⁽ⁿ⁾(c)‖ ≤
(M / ρ) (N t ^ (N - 1) / (1 - t) + t ^ N / (1 - t) ^ 2)`.
For `N = 0` the truncated subtraction `N - 1 = 0` makes the first summand vanish, leaving the
bound `(M / ρ) / (1 - t) ^ 2` on `‖f' z‖`. -/
theorem norm_deriv_sub_deriv_taylorSeries_partialSum_le (hf : DiffContOnCl ℂ f (ball c ρ))
    (hM : ∀ w ∈ sphere c ρ, ‖f w‖ ≤ M) (hrρ : r < ρ) (N : ℕ) (hz : ‖z - c‖ ≤ r) :
    ‖deriv f z -
        ∑ n ∈ range N, (n ! : ℂ)⁻¹ • ((n : ℂ) * (z - c) ^ (n - 1)) • iteratedDeriv n f c‖ ≤
      M / ρ * (N * (r / ρ) ^ (N - 1) / (1 - r / ρ) + (r / ρ) ^ N / (1 - r / ρ) ^ 2) := by
  have h := hf.norm_iteratedDeriv_sub_iteratedDeriv_taylorSeries_partialSum_le hM hrρ hz 1 N
  rw [TauCeti.iteratedDeriv_sum_range_pow_sub_smul] at h
  simpa [Nat.descFactorial_one, iteratedDeriv_one, sum_range_succ, smul_comm _ ((_ : ℂ)⁻¹),
    add_comm] using h

end DiffContOnCl

omit [CompleteSpace E] in
/-- For a nonempty compact subset `K` of an open disc on which `f` is holomorphic, there are a
smaller disc `ball c ρ'` on whose closure `f` is holomorphic and continuous, a bound `M` for `f`
on its boundary circle, and a closed disc `closedBall c r`, `r < ρ'`, containing `K`. -/
private theorem exists_bound_closedBall_of_isCompact (hf : DifferentiableOn ℂ f (ball c ρ))
    {K : Set ℂ} (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) (hne : K.Nonempty) :
    ∃ ρ' M r : ℝ, 0 < ρ' ∧ DiffContOnCl ℂ f (ball c ρ') ∧ (∀ w ∈ sphere c ρ', ‖f w‖ ≤ M) ∧
      0 ≤ r ∧ r < ρ' ∧ K ⊆ closedBall c r := by
  obtain ⟨r, hrρ, hKr⟩ := exists_lt_subset_ball hK.isClosed hKρ
  obtain ⟨ρ', hrρ', hρ'ρ⟩ := exists_between hrρ
  obtain ⟨w, hw⟩ := hne
  have hr : 0 < r := pos_of_mem_ball (hKr hw)
  have hf' := hf.diffContOnCl_ball (closedBall_subset_ball hρ'ρ)
  obtain ⟨M, hM⟩ := (isCompact_sphere c ρ').exists_bound_of_continuousOn
    (hf'.continuousOn_ball.mono sphere_subset_closedBall)
  exact ⟨ρ', M, r, hr.trans hrρ', hf', hM, hr.le, hrρ', hKr.trans ball_subset_closedBall⟩

namespace DifferentiableOn

/-- **Normal convergence of every differentiated Taylor series on compact sets.** If `f` is
holomorphic on `ball c ρ`, then for every compact `K ⊆ ball c ρ` and every derivative order `j`,
the series of suprema over `K` of the norms of the termwise `j`-th derivatives of the Taylor
terms is summable. -/
theorem summable_iSup_norm_iteratedDeriv_taylorSeries_term
    (hf : DifferentiableOn ℂ f (ball c ρ)) {K : Set ℂ} (hK : IsCompact K)
    (hKρ : K ⊆ ball c ρ) (j : ℕ) :
    Summable fun n : ℕ ↦ ⨆ z : K,
      ‖(n ! : ℂ)⁻¹ • ((n.descFactorial j : ℂ) * ((z : ℂ) - c) ^ (n - j)) •
        iteratedDeriv n f c‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨ρ', M, r, hρ', hf', hM, hr, hrρ', hKr⟩ :=
    exists_bound_closedBall_of_isCompact hf hK hKρ hne
  have ht0 : 0 ≤ r / ρ' := div_nonneg hr hρ'.le
  have hsum : Summable fun n : ℕ ↦ (n.descFactorial j : ℝ) * (r / ρ') ^ (n - j) :=
    (TauCeti.hasSum_descFactorial_mul_geometric_sub_of_norm_lt_one j (t := r / ρ')
      (by rwa [Real.norm_of_nonneg ht0, div_lt_one hρ'])).summable
  exact TauCeti.summable_iSup_norm_of_le
    (u := fun n z ↦ (n ! : ℂ)⁻¹ •
      ((n.descFactorial j : ℂ) * (z - c) ^ (n - j)) • iteratedDeriv n f c)
    (hsum.mul_left (M / ρ' ^ j))
    fun n z hz ↦ hf'.norm_iteratedDeriv_taylorSeries_term_le hρ' hM n j
      (mem_closedBall_iff_norm.1 (hKr hz))

/-- **Normal convergence of the Taylor series on compact sets.** If `f` is holomorphic on
`ball c ρ`, then for every compact `K ⊆ ball c ρ` the series of suprema over `K` of the norms of
the Taylor terms of `f` at `c` is summable. -/
theorem summable_iSup_norm_taylorSeries_term (hf : DifferentiableOn ℂ f (ball c ρ)) {K : Set ℂ}
    (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) :
    Summable fun n : ℕ ↦ ⨆ z : K, ‖(n ! : ℂ)⁻¹ • ((z : ℂ) - c) ^ n • iteratedDeriv n f c‖ := by
  simpa using hf.summable_iSup_norm_iteratedDeriv_taylorSeries_term hK hKρ 0

/-- **Normal convergence of the differentiated Taylor series on compact sets.** If `f` is
holomorphic on `ball c ρ`, then for every compact `K ⊆ ball c ρ` the series of suprema over `K` of
the norms of the termwise derivatives `(n!)⁻¹ • (n (z - c) ^ (n - 1)) • f⁽ⁿ⁾(c)` of the Taylor
terms is summable. -/
theorem summable_iSup_norm_deriv_taylorSeries_term (hf : DifferentiableOn ℂ f (ball c ρ))
    {K : Set ℂ} (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) :
    Summable fun n : ℕ ↦
      ⨆ z : K, ‖(n ! : ℂ)⁻¹ • ((n : ℂ) * ((z : ℂ) - c) ^ (n - 1)) • iteratedDeriv n f c‖ := by
  simpa only [Nat.descFactorial_one, pow_one] using
    hf.summable_iSup_norm_iteratedDeriv_taylorSeries_term hK hKρ 1

/-- **Uniform convergence of the Taylor partial sums.** If `f` is holomorphic on `ball c ρ`, then
its Taylor partial sums at `c` converge to `f` uniformly on every closed disc `closedBall c r` with
`r < ρ`, at the geometric rate of `DiffContOnCl.norm_sub_taylorSeries_partialSum_le` on any disc
`ball c ρ'` with `r < ρ' < ρ`. -/
theorem tendstoUniformlyOn_taylorSeries_partialSum (hf : DifferentiableOn ℂ f (ball c ρ))
    (hrρ : r < ρ) :
    TendstoUniformlyOn (fun N z ↦ ∑ n ∈ range N, (n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c)
      f atTop (closedBall c r) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  obtain ⟨ρ', M, r', hρ', hf', hM, hr', hr'ρ', hrr'⟩ := exists_bound_closedBall_of_isCompact hf
    (isCompact_closedBall c r) (closedBall_subset_ball hrρ) (nonempty_closedBall.2 hr)
  have hlim : Tendsto (fun N : ℕ ↦ M * (r' / ρ') ^ N / (1 - r' / ρ')) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr' hρ'.le)
      ((div_lt_one hρ').2 hr'ρ')).const_mul M).div_const (1 - r' / ρ')
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN z hz
  rw [dist_eq_norm]
  exact (hf'.norm_sub_taylorSeries_partialSum_le hM hr'ρ' N
    (mem_closedBall_iff_norm.1 (hrr' hz))).trans_lt hN

end DifferentiableOn

/-- **Uniform convergence of the Taylor sections on a closed disc.** If `f : ℂ → A` is analytic at
every point of `closedBall c R`, then the truncations of its Taylor series at `c`, evaluated at
`z - c`, converge to `f z` uniformly on `closedBall c R`. -/
theorem AnalyticOnNhd.tendstoUniformlyOn_eval_trunc_taylorSeries
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {f : ℂ → A} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    TendstoUniformlyOn (fun n z ↦
      (PowerSeries.trunc n (TauCeti.taylorSeries f c)).eval (algebraMap ℂ A (z - c))) f
      atTop (closedBall c R) := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [closedBall_eq_empty.2 hR]
  -- `f` is analytic on a larger disc.
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c R).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [thickening_closedBall hδ hR] at hsub
  have hd : DifferentiableOn ℂ f (ball c (δ + R)) := fun z hz ↦
    (hsub hz).differentiableAt.differentiableWithinAt
  refine (hd.tendstoUniformlyOn_taylorSeries_partialSum (lt_add_of_pos_left R hδ)).congr
    (.of_forall fun n z _ ↦ ?_)
  have hfc : AnalyticAt ℂ f c := hf c (mem_closedBall_self hR)
  simp only [PowerSeries.eval_trunc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hfc.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv, ← map_pow,
    ← Algebra.commutes, ← Algebra.smul_def, smul_comm]

open Polynomial PowerSeries TauCeti in
/-- If the coefficients of polynomials `q i` of bounded degree converge to those of `q'`, and `N i`
tends to infinity, then the truncations below degree `N i` of the Taylor series of `H (q i)`
converge to `H q'` uniformly on a closed disk on which `H` is analytic. -/
theorem AnalyticOnNhd.tendstoUniformlyOn_eval_trunc_mul
    {H : ℂ → ℂ} {R : ℝ} {ι : Type*} {l : Filter ι}
    (hH : AnalyticOnNhd ℂ H (closedBall 0 R)) {M : ℕ} {N : ι → ℕ} (hN : Tendsto N l atTop)
    {q : ι → ℂ[X]} {q' : ℂ[X]} (hq : ∀ᶠ i in l, (q i).natDegree ≤ M)
    (hc : ∀ j, Tendsto (fun i ↦ (q i).coeff j) l (𝓝 (q'.coeff j))) :
    TendstoUniformlyOn (fun i z ↦ (trunc (N i) (taylorSeries H 0 * (q i : PowerSeries ℂ))).eval z)
      (fun z ↦ H z * q'.eval z) l (closedBall 0 R) := by
  rcases l.eq_or_neBot with rfl | _
  · exact fun _ _ ↦ eventually_bot
  have hq' : q'.natDegree ≤ M := natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦
    tendsto_nhds_unique (hc j) <| tendsto_const_nhds.congr' <| hq.mono fun i hi ↦
      (coeff_eq_zero_of_natDegree_lt (hi.trans_lt hj)).symm
  set K : Set ℂ := closedBall 0 R
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- Compute in the topological algebra `C(K, ℂ)`.
  let H' : C(K, ℂ) := ⟨K.domRestrict H, hH.continuousOn.domRestrict⟩
  let S (n : ℕ) : C(K, ℂ) := (trunc n (taylorSeries H 0)).toContinuousMapOn K
  let P (j : ℕ) : C(K, ℂ) := (Polynomial.X ^ j : ℂ[X]).toContinuousMapOn K
  have hS : Tendsto S atTop (𝓝 H') := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    change TendstoUniformly (fun n (z : K) ↦ S n z) (fun z ↦ H z) atTop
    simpa [S, Function.comp_def] using
      tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1
        hH.tendstoUniformlyOn_eval_trunc_taylorSeries
  have hsum : Tendsto (fun i ↦ ∑ j ∈ Finset.range (M + 1), (q i).coeff j • (S (N i - j) * P j)) l
      (𝓝 (∑ j ∈ Finset.range (M + 1), q'.coeff j • (H' * P j))) :=
    tendsto_finsetSum _ fun j _ ↦ (hc j).smul
      ((hS.comp ((tendsto_sub_atTop_nat j).comp hN)).mul_const _)
  rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hsum
  have h : TendstoUniformlyOn (fun i z ↦ ∑ j ∈ Finset.range (M + 1),
      (q i).coeff j * ((trunc (N i - j) (taylorSeries H 0)).eval z * z ^ j))
      (fun z ↦ ∑ j ∈ Finset.range (M + 1), q'.coeff j * (H z * z ^ j)) l K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    convert hsum using 1
    · funext i z
      simp [S, P]
    · funext z
      simp [H', P]
  refine (h.congr (hq.mono fun i hi z _ ↦ ?_)).congr_right fun z _ ↦ ?_
  · simp [trunc_mul_coe_eq_sum _ (Nat.lt_succ_of_le hi), eval_finsetSum, mul_assoc, mul_left_comm]
  · simp [eval_eq_sum_range' (Nat.lt_succ_of_le hq'), Finset.mul_sum, mul_left_comm]
