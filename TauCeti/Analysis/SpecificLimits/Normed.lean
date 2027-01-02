/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Geometric series and affine error bounds in normed spaces

The norms of the powers of an element in the open unit ball form a summable series, even when
the seminorm is not normalized. The same holds after multiplication by bounded coefficients.
Completeness then gives summability in the ring itself. A double series dominated in norm by
a product of two nonnegative geometric sequences with ratios less than one is absolutely
summable (`TauCeti.summable_norm_of_norm_le_mul_pow_mul_pow`). In a complete seminormed group, a
sequence whose consecutive norms shrink by factors `C ρᵏ` with `ρ < 1` is summable, by the ratio
test. In a non-unital seminormed ring, a recurrence `f (n + 1) = m n * f n` whose multipliers
converge to a limit of norm less than one gives an absolutely summable sequence, even when some
terms vanish (`TauCeti.summable_norm_of_eq_mul_of_tendsto`). In any seminormed ring, the shifted
polynomial-geometric terms `(n + c) ^ k * r ^ n` tend to zero whenever `‖r‖ < 1`, which absorbs
polynomial growth after shifting an index; under the same hypothesis `‖r‖ < 1`, in any normed
ring with summable geometric series, the series `∑ (n + c) ^ k * r ^ n` is summable.
Summability of `∑ n * f n * r ^ n` and `∑ f n * r ^ n` yields summability of
`∑ (n + 1) * f n * r ^ (n + 1)`. On the closed unit ball away from `1`, the
geometric partial sums are bounded by `2 / ‖x - 1‖`, so over a real normed division algebra the
Cesàro means `N⁻¹ ∑_{i < N} xⁱ` of the geometric sequence tend to zero. **Dirichlet's test**
holds for coefficients of bounded variation tending to zero: their products with a sequence of
bounded partial sums have Cauchy partial sums.
An eventual affine error recursion `‖xᵢ₊₁ - x₀‖ ≤ q ‖xᵢ - x₀‖ + c`, with `0 ≤ q < 1`,
bounds the limiting error by `limsup ‖xᵢ - x₀‖ ≤ c / (1 - q)`.
For convergent weighted series, `norm_sub_sum_Icc_smul_le_of_tendsto` uses the finite Abel
inequality `norm_sum_Ioc_smul_le` to bound the tail after `K` terms by `2 B w (K + 1)`.

An integer-indexed sequence tending to zero along the cofinite filter vanishes at the start of
any arithmetic progression with nonzero step along which its norms are nondecreasing
(`TauCeti.eq_zero_of_tendsto_cofinite_of_norm_le_step`). It vanishes along an arithmetic-step
subsequence if each norm is bounded by a geometrically decaying multiple of a later norm
(`TauCeti.eq_zero_of_tendsto_cofinite_of_contracting_step`).

In a normed division ring, a geometric series indexed by positive integers sums to `r / (1 - r)`
for `‖r‖ < 1`.

Over a normed field, the evaluations below specialize Mathlib's binomial geometric-series
formula to linear and quadratic coefficients, without requiring completeness or an ultrametric
norm; the affine case `∑ (a k + b) xᵏ` holds more generally in a normed division ring. A power
series with coefficients `a, b, c, c, …` sums to `a + b z + c z² / (1 - z)`
(`TauCeti.hasSum_mul_pow_of_eq_add_two`), and a sequence `b, a, a r, a r², …` sums to
`b + a / (1 - r)` (`TauCeti.hasSum_of_succ_eq_geometric`).
The generating function `∑ h_m(x, y) zᵐ` of the complete homogeneous symmetric polynomials
`h_m(x, y) = ∑_{i ≤ m} xⁱ y^{m-i}` in two variables is `((1 - x z)(1 - y z))⁻¹`
(`TauCeti.hasSum_geom_sum₂_mul_pow`), by the Cauchy product of two geometric series.
Finite products of geometric series converge unconditionally over all exponent vectors,
giving the product Cauchy kernel expansion. Over a complete normed field, the Lambert series
`∑_{n ≥ 1} f(qⁿw)` is the power series `∑_{k ≥ 1} c(k - 1) qᵏ wᵏ / (1 - qᵏ)` in `w` for every
power series `f(z) = ∑_{k ≥ 0} c(k) z^(k + 1)` whose coefficients grow slowly enough. This applies
to `z / (1 - z)²`, `z² / (1 - z)³` and `z / (1 - z)³`, whose coefficients are binomial. The
underlying double series converges in every complete seminormed ring
(`Summable.summable_lambert`).

The geometric weights `(1 - q) qᵏ` sum to `1` and have mean `q / (1 - q)`, so over a normed
field they average an affine function `c k + B` of `k` to `c q / (1 - q) + B`. For `‖d‖ > 1` the
shifted series `∑ₘ C d⁻⁽ᵐ⁺¹⁾` sums to `C / (d - 1)`, the bound behind Tate's limit.

A quadratic exponent outgrows the factorial: `aⁿ γ^{n (n - 1) / 2} / n! → ∞` for `a > 0` and
`γ > 1` (`TauCeti.tendsto_pow_mul_pow_choose_two_div_factorial_atTop`).
This result is adapted from B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>),
file `MSSS/GibbsPointProcesses/Finite.lean`,
`tsum_ofReal_mul_pow_quadratic_div_factorial_eq_top`.

Dirichlet's test `Filter.Tendsto.cauchySeq_series_smul_of_summable_norm_sub` is adapted from the
lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/AnalyticProperties.lean`, where it is
`exists_tendsto_sum_mul_of_bdd_variation`.

## Main results

* `TauCeti.limsup_norm_le_of_refinement_bound`: the limiting error of an eventual affine
  error recursion with `0 ≤ q < 1` is at most `c / (1 - q)`.
* `TauCeti.tendsto_sqrt_mul_pow_of_lt_one`: `√n ηⁿ → 0` for `0 ≤ η < 1`.
* `TauCeti.not_tendsto_pow_of_one_le_norm`: `rⁿ` has no limit if `r ≠ 1` and `1 ≤ ‖r‖`.
-/

public section

namespace TauCeti

open Filter Topology in
/-- A geometric sequence tends to zero if and only if its ratio has norm less than one
or its initial value is zero. -/
theorem tendsto_pow_mul_nhds_zero_iff {D : Type*} [NormedDivisionRing D] (a x : D) :
    Tendsto (fun n : ℕ ↦ a ^ n * x) atTop (𝓝 0) ↔ (1 ≤ ‖a‖ → x = 0) := by
  by_cases hx : x = 0
  · simp [hx]
  simpa only [zero_mul, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, hx, imp_false, not_le] using
    (Filter.tendsto_mul_iff_of_ne_zero (f := fun n : ℕ ↦ a ^ n) (l := atTop)
      (x := (0 : D)) tendsto_const_nhds hx)

open Filter Topology in
/-- A sequence tending to zero along the cofinite filter vanishes at the start of an arithmetic
progression with nonzero step along which its norms are nondecreasing. -/
lemma eq_zero_of_tendsto_cofinite_of_norm_le_step {E : Type*} [NormedAddCommGroup E]
    {a : ℤ → E} (ha : Tendsto a cofinite (𝓝 0)) {n s : ℤ} (hs : s ≠ 0)
    (hle : ∀ k : ℕ, ‖a (n + (k : ℤ) * s)‖ ≤ ‖a (n + ((k : ℤ) + 1) * s)‖) : a n = 0 := by
  have hmono : Monotone (fun k : ℕ ↦ ‖a (n + (k : ℤ) * s)‖) :=
    monotone_nat_of_le_succ fun k ↦ by simpa only [Nat.cast_succ] using hle k
  have hinj : Function.Injective (fun k : ℕ ↦ n + (k : ℤ) * s) := fun _ _ hij ↦ by
    exact_mod_cast mul_right_cancel₀ hs (add_left_cancel hij)
  have hlim : Tendsto (fun k : ℕ ↦ ‖a (n + (k : ℤ) * s)‖) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact tendsto_norm_zero.comp (ha.comp hinj.tendsto_cofinite)
  have hnorm := hmono.ge_of_tendsto hlim 0
  exact norm_eq_zero.mp (le_antisymm (by simpa using hnorm) (norm_nonneg _))

open Filter Topology in
/-- A sequence tending to zero along the cofinite filter vanishes along an arithmetic-step
subsequence if each norm is bounded by the norm a step later times a geometrically decaying
factor. -/
lemma eq_zero_of_tendsto_cofinite_of_contracting_step {E : Type*} [NormedAddCommGroup E]
    {a : ℤ → E} (ha : Tendsto a cofinite (𝓝 0)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {C : ℝ} {d : ℕ} {s : ℤ} (hs : s ≠ 0) {f : ℕ → ℤ}
    (hf_step : ∀ k, f (k + d) = f k + s)
    (hbound : ∀ k, ‖a (f k)‖ ≤ (r ^ k * C) * ‖a (f (k + d))‖) : ∀ k, a (f k) = 0 := by
  have hd : 0 < d := by
    by_contra! h
    have hz : d = 0 := Nat.eq_zero_of_le_zero h
    exact hs (by simpa [hz, eq_comm] using hf_step 0)
  have hpow : Tendsto (fun k : ℕ ↦ r ^ k * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually (ge_mem_nhds zero_lt_one))
  have hf_iter (k j : ℕ) : f (k + j * d) = f k + (j : ℤ) * s := by
    simpa only [AddConstMap.coe_mk, Nat.nsmul_eq_mul, Int.nsmul_eq_mul] using
      AddConstMapClass.map_add_nsmul (⟨f, hf_step⟩ :
      AddConstMap ℕ ℤ d s) k j
  have htail k (hk : N ≤ k) : a (f k) = 0 :=
    eq_zero_of_tendsto_cofinite_of_norm_le_step ha hs fun j ↦ by
      have h1 := hbound (k + j * d)
      rw [hf_iter k j, show k + j * d + d = k + (j + 1) * d by ring, hf_iter k (j + 1)] at h1
      exact h1.trans <| (mul_le_mul_of_nonneg_right (hN _ (by omega)) (norm_nonneg _)).trans
        (one_mul _).le
  intro k; by_contra hne; generalize hm : N - k = m0
  induction m0 using Nat.strong_induction_on generalizing k with
  | _ _ ih =>
    by_cases hk : N ≤ k; · exact hne (htail k hk)
    exact ih (N - (k + d)) (by omega) (k + d) (fun hz ↦ hne <| norm_eq_zero.mp <| le_antisymm
      (by simpa [hz] using hbound k) (norm_nonneg _)) rfl

/-- An eventual error recursion `‖xᵢ₊₁ - x₀‖ ≤ q ‖xᵢ - x₀‖ + c` with `0 ≤ q < 1` has
`limsup ‖xᵢ - x₀‖ ≤ c / (1 - q)`.

This is the affine error recursion of B. Braams, `lean-NASC`,
file `NASC/DirectMethods/QR.lean`. -/
theorem limsup_norm_le_of_refinement_bound {E : Type*} [SeminormedAddGroup E] (x : ℕ → E)
    (x₀ : E) {q c : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ᶠ i in Filter.atTop, ‖x (i + 1) - x₀‖ ≤ q * ‖x i - x₀‖ + c) :
    Filter.limsup (fun i ↦ ‖x i - x₀‖) Filter.atTop ≤ c / (1 - q) :=
  limsup_le_div_one_sub_of_le_mul_add
    (Filter.isCoboundedUnder_le_of_le Filter.atTop (fun _ ↦ norm_nonneg _)) hq hq' h

/-- A geometric series divided termwise by a constant is summable exactly when the divisor
is zero or the ratio has norm less than one. -/
theorem summable_geometric_div_const_iff {K : Type*} [NormedDivisionRing K] (w c : K) :
    (Summable fun k : ℕ ↦ w ^ k / c) ↔ c = 0 ∨ ‖w‖ < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [summable_zero]
  · rw [summable_div_const_iff hc, summable_geometric_iff_norm_lt_one]
    simp [hc]

/-- In a normed division ring, the geometric series over the positive integers sums to
`r / (1 - r)` whenever `‖r‖ < 1`. -/
theorem hasSum_geometric_pnat {K : Type*} [NormedDivisionRing K] {r : K} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ+ ↦ r ^ (n : ℕ)) (r / (1 - r)) := by
  refine (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ r ^ n)).2 ?_
  simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hr).mul_left r

/-- The norms of the powers of an element in the open unit ball are summable in a seminormed
ring, without requiring a normalized seminorm. -/
theorem summable_norm_pow_of_norm_lt_one {K : Type*} [SeminormedRing K]
    {q : K} (hq : ‖q‖ < 1) : Summable (fun n : ℕ ↦ ‖q ^ n‖) := by
  -- The positive-degree estimate does not require any bound on the seminorm of one.
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_pow_le' q n.succ_pos)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq))

/-- For `‖q‖ < 1` the norms `‖qⁿ⁺¹ w‖` are summable. -/
theorem summable_norm_pow_succ_mul {S : Type*} [SeminormedRing S]
    {q : S} (hq : ‖q‖ < 1) (w : S) :
    Summable fun n : ℕ ↦ ‖q ^ (n + 1) * w‖ := by
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_mul_le _ _)
    (((summable_nat_add_iff 1).2 (summable_norm_pow_of_norm_lt_one hq)).mul_right ‖w‖)

/-- A double series dominated in norm by a product of two nonnegative geometric sequences
with ratios less than one is absolutely summable. -/
theorem summable_norm_of_norm_le_mul_pow_mul_pow {E : Type*} [SeminormedAddGroup E]
    {f : ℕ × ℕ → E} {C r s : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (hs₀ : 0 ≤ s) (hs : s < 1)
    (hf : ∀ m n, ‖f (m, n)‖ ≤ C * (r ^ m * s ^ n)) :
    Summable fun p ↦ ‖f p‖ := by
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, n⟩ ↦ hf m n)
    (((summable_geometric_of_lt_one hr₀ hr).mul_of_nonneg
      (summable_geometric_of_lt_one hs₀ hs) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left C)

/-- A geometric series with bounded coefficients is absolutely summable in a seminormed ring
when the parameter belongs to the open unit ball. -/
theorem summable_norm_mul_pow_of_norm_le {K : Type*} [SeminormedRing K]
    {b : ℕ → K} {C : ℝ} (hb : ∀ n, ‖b n‖ ≤ C) {q : K} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖b n * q ^ n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_pow_of_norm_lt_one hq).mul_left C)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))

/-- A geometric series with bounded coefficients is summable in a complete seminormed ring
when the parameter belongs to the open unit ball. -/
theorem summable_mul_pow_of_norm_le {K : Type*} [SeminormedRing K] [CompleteSpace K]
    {b : ℕ → K} {C : ℝ} (hb : ∀ n, ‖b n‖ ≤ C) {q : K} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ b n * q ^ n) :=
  (summable_norm_mul_pow_of_norm_le hb hq).of_norm

/-- A sequence whose consecutive norms shrink by a factor `C ρᵏ` with `ρ < 1` is summable. -/
theorem summable_of_norm_succ_le_mul_pow {E : Type*} [SeminormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} {C ρ : ℝ} (hρ : ρ < 1) (h : ∀ k, ‖f (k + 1)‖ ≤ C * ρ ^ k * ‖f k‖) :
    Summable f := by
  rcases le_or_gt 0 ρ with hρ₀ | hρ₀
  · have ht : Filter.Tendsto (fun k : ℕ ↦ C * ρ ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ).const_mul C
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [(tendsto_order.1 ht).2 (1 / 2) (by norm_num)] with k hk
    exact (h k).trans (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  · -- For `ρ < 0` the factors `C ρᵏ` and `C ρᵏ⁺¹` cannot both be positive, so `‖f n‖` dies out.
    have hstep (k : ℕ) (hk : C * ρ ^ k ≤ 0) : ‖f (k + 1)‖ ≤ 0 :=
      (h k).trans (mul_nonpos_of_nonpos_of_nonneg hk (norm_nonneg _))
    have hzero (j : ℕ) (hj : ‖f j‖ ≤ 0) (n : ℕ) : ‖f (j + n)‖ ≤ 0 := by
      induction n with
      | zero => exact hj
      | succ n ih =>
        have h1 := h (j + n)
        rw [← add_assoc]
        rwa [le_antisymm ih (norm_nonneg _), mul_zero] at h1
    obtain ⟨j, hj2, hj⟩ : ∃ j ≤ 2, ‖f j‖ ≤ 0 := by
      rcases le_or_gt C 0 with hC | hC
      · exact ⟨1, by norm_num, hstep 0 (by simpa using hC)⟩
      · exact ⟨2, le_rfl, hstep 1 (by simpa using mul_neg_of_pos_of_neg hC hρ₀ |>.le)⟩
    refine Summable.of_norm_bounded_eventually_nat (g := fun _ ↦ 0) summable_zero ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simpa [add_tsub_cancel_of_le (hj2.trans hn)] using hzero j hj (n - j)

/-- The ratio test for a sequence given by a multiplicative recurrence `f (n + 1) = m n * f n`.
A limiting multiplier of norm less than one gives absolute summability, without dividing by the
terms, so terminating sequences are included. -/
theorem summable_norm_of_eq_mul_of_tendsto {R : Type*} [NonUnitalSeminormedRing R]
    {f m : ℕ → R} {l : R} (hf : ∀ n, f (n + 1) = m n * f n)
    (hm : Filter.Tendsto m Filter.atTop (nhds l)) (hl : ‖l‖ < 1) : Summable fun n ↦ ‖f n‖ := by
  obtain ⟨r, hlr, hr⟩ := exists_between hl
  apply summable_of_ratio_norm_eventually_le hr
  filter_upwards [hm.norm.eventually_le_const hlr] with n hn
  rw [norm_norm, norm_norm, hf]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- For `0 ≤ η < 1`, `√n ηⁿ → 0`, since `√n ηⁿ ≤ n ηⁿ`. -/
theorem tendsto_sqrt_mul_pow_of_lt_one {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) :
    Filter.Tendsto (fun n : ℕ ↦ √(n : ℝ) * η ^ n) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    (tendsto_self_mul_const_pow_of_lt_one hη₀ hη)
  gcongr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast hn))

open Filter Topology in
/-- In a normed ring with multiplicative norm, the powers of `r` have no limit if `r ≠ 1` and
`1 ≤ ‖r‖`: a limit `M` would satisfy `r * M = M`, so `M = 0`, which forces `‖r‖ < 1`. -/
theorem not_tendsto_pow_of_one_le_norm {R : Type*} [NormedRing R] [NormMulClass R] {r : R}
    (hr : r ≠ 1) (h : 1 ≤ ‖r‖) (M : R) : ¬ Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 M) := by
  intro hM
  have hfix : r * M = M := isFixedPt_of_tendsto_iterate (f := (r * ·)) (x := 1)
    (by simpa only [mul_left_iterate_apply_one] using hM) (by fun_prop)
  have hM0 : M = 0 := (mul_eq_zero.1 (by rw [sub_mul, hfix, one_mul, sub_self] :
    (r - 1) * M = 0)).resolve_left (sub_ne_zero.2 hr)
  rw [hM0, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hM
  exact hM.not_ge h

/-- For any shift `c` and `r` with `‖r‖ < 1` in a seminormed ring, the shifted
polynomial-geometric sequence `(n + c) ^ k * r ^ n` tends to `0`. This is useful for absorbing
polynomial growth after shifting an index. -/
theorem tendsto_add_pow_mul_pow_of_norm_lt_one {R : Type*} [SeminormedRing R] (c : R) (k : ℕ)
    {r : R} (hr : ‖r‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : R) + c) ^ k * r ^ n) Filter.atTop (nhds 0) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr
  -- for `n ≥ 1`, `‖(n + c) ^ k * r ^ n‖ ≤ (‖1‖ + ‖c‖) ^ k * (n ^ k * ‖r‖ ^ n)`, and Mathlib's
  -- unshifted limit sends the right-hand side to `0`
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    ((abs_norm r).trans_lt hr)).const_mul ((‖(1 : R)‖ + ‖c‖) ^ k)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_norm_pow_le r] with n hn hrn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnc : ‖(n : R) + c‖ ≤ (‖(1 : R)‖ + ‖c‖) * n :=
    calc ‖(n : R) + c‖ ≤ n * ‖(1 : R)‖ + ‖c‖ := (norm_add_le _ _).trans (by
          gcongr; exact Nat.norm_cast_le n)
      _ ≤ (‖(1 : R)‖ + ‖c‖) * n := by nlinarith [norm_nonneg c]
  calc ‖((n : R) + c) ^ k * r ^ n‖ ≤ ‖(n : R) + c‖ ^ k * ‖r‖ ^ n :=
        (norm_mul_le _ _).trans <| mul_le_mul (norm_pow_le' _ hk) hrn (norm_nonneg _)
          (by positivity)
    _ ≤ ((‖(1 : R)‖ + ‖c‖) * n) ^ k * ‖r‖ ^ n := by gcongr
    _ = (‖(1 : R)‖ + ‖c‖) ^ k * (n ^ k * ‖r‖ ^ n) := by rw [mul_pow]; ring

/-- For any shift `c` and `r` with `‖r‖ < 1` in a normed ring with summable geometric series,
the shifted polynomial-geometric series `∑' n, (n + c) ^ k * r ^ n` is summable. -/
theorem summable_add_pow_mul_geometric_of_norm_lt_one {R : Type*} [NormedRing R]
    [HasSummableGeomSeries R] (c : R) (k : ℕ) {r : R} (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ ↦ ((n : R) + c) ^ k * r ^ n) := by
  have hsum : Summable fun n : ℕ ↦
      ∑ i ∈ Finset.range (k + 1), (c ^ (k - i) * (k.choose i : R)) * ((n : R) ^ i * r ^ n) :=
    summable_sum fun i _ ↦ (summable_pow_mul_geometric_of_norm_lt_one i hr).mul_left _
  refine hsum.congr fun n ↦ ?_
  rw [(Nat.cast_commute n c).add_pow k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← Nat.cast_pow, (Nat.cast_commute (n ^ i) _).symm.eq, Nat.cast_pow,
    ← mul_assoc]

/-- Summability of `n * f n * r ^ n` and `f n * r ^ n` yields summability of
`(n + 1) * f n * r ^ (n + 1)`. -/
theorem summable_add_one_mul_pow_succ {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] {f : ℕ → R} {r : R}
    (hnf : Summable fun n : ℕ => (n : R) * f n * r ^ n)
    (hf : Summable fun n : ℕ => f n * r ^ n) :
    Summable fun n : ℕ => ((n : R) + 1) * f n * r ^ (n + 1) := by
  refine ((hnf.mul_left r).add (hf.mul_left r)).congr fun n => ?_
  rw [pow_succ r n]
  ring

/-- On the closed unit ball of a normed division ring, away from `1`, the partial sums of the
geometric series `∑ xⁱ` are bounded by `2 / ‖x - 1‖`. These are the bounded partial sums fed to
Dirichlet's test below on the unit circle. -/
theorem norm_geom_sum_le {D : Type*} [NormedDivisionRing D] {x : D} (hx : ‖x‖ ≤ 1)
    (hx1 : x ≠ 1) (n : ℕ) : ‖∑ i ∈ Finset.range n, x ^ i‖ ≤ 2 / ‖x - 1‖ := by
  rw [geom_sum_eq hx1, norm_div]
  gcongr
  calc ‖x ^ n - 1‖ ≤ ‖x ^ n‖ + ‖(1 : D)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by
      gcongr
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
      · simp
    _ = 2 := one_add_one_eq_two

/-- On the closed unit ball of a real normed division algebra, away from `1`, the Cesàro
means `N⁻¹ ∑_{i < N} xⁱ` of the geometric sequence tend to `0`, since the partial sums stay
bounded by `norm_geom_sum_le`. -/
theorem tendsto_inv_natCast_smul_geom_sum {D : Type*} [NormedDivisionRing D] [NormedSpace ℝ D]
    {x : D} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, x ^ i) Filter.atTop
      (nhds 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / ‖x - 1‖)) (fun N ↦ ?_) ?_
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact norm_geom_sum_le hx hx1 N
  · simpa using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖x - 1‖)

/-- **Dirichlet's test** for coefficients of bounded variation. If `f n → 0`, the series of the
differences `‖f (n + 1) - f n‖` converges, and the partial sums of `z` are bounded, then the
partial sums of `∑ f n • z n` form a Cauchy sequence. Mathlib's
`Monotone.cauchySeq_series_mul_of_tendsto_zero_of_bounded` is the case of a monotone real `f`. -/
theorem _root_.Filter.Tendsto.cauchySeq_series_smul_of_summable_norm_sub {R E : Type*}
    [SeminormedRing R] [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] {f : ℕ → R}
    {z : ℕ → E} {b : ℝ} (hf0 : Filter.Tendsto f Filter.atTop (nhds 0))
    (hvar : Summable fun n ↦ ‖f (n + 1) - f n‖) (hzb : ∀ n, ‖∑ i ∈ Finset.range n, z i‖ ≤ b) :
    CauchySeq fun n ↦ ∑ i ∈ Finset.range n, f i • z i := by
  rw [← cauchySeq_shift 1]
  simp_rw [Finset.sum_range_by_parts _ _ (_ + 1), add_tsub_cancel_right, sub_eq_add_neg]
  refine CauchySeq.add (Filter.Tendsto.cauchySeq (x := 0) ?_) (CauchySeq.neg ?_)
  · have hzb' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (norm ∘ fun n ↦ ∑ i ∈ Finset.range (n + 1), z i) :=
      Filter.isBoundedUnder_of ⟨b, fun n ↦ hzb (n + 1)⟩
    exact hf0.op_zero_isBoundedUnder_le hzb' (· • ·) norm_smul_le
  · refine cauchySeq_range_of_norm_bounded (g := fun i ↦ b * ‖f (i + 1) + -f i‖)
      (by simpa only [← sub_eq_add_neg] using (hvar.mul_left b).hasSum.tendsto_sum_nat.cauchySeq)
      fun i ↦ ?_
    rw [mul_comm]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hzb _) (norm_nonneg _))

section GeometricBounds

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If `‖cₙ‖ ≤ C Bⁿ` and `‖σ‖ ≤ (2B)⁻¹`, then `‖σⁿ cₙ‖ ≤ C (1 / 2)ⁿ`. -/
theorem norm_pow_smul_le_of_geometric_bound {C B : ℝ} {σ : 𝕜} {c : ℕ → E}
    (hc : ∀ n, ‖c n‖ ≤ C * B ^ n) (hσ : ‖σ‖ ≤ (2 * B)⁻¹) (n : ℕ) :
    ‖σ ^ n • c n‖ ≤ C * (1 / 2) ^ n := by
  have h2B : 0 ≤ (2 * B)⁻¹ := (norm_nonneg σ).trans hσ
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hc 0)
  rw [norm_smul, norm_pow]
  calc ‖σ‖ ^ n * ‖c n‖ ≤ (2 * B)⁻¹ ^ n * (C * B ^ n) := by gcongr; exact hc n
    _ = C * ((2 * B)⁻¹ * B) ^ n := by ring
    _ ≤ C * (1 / 2) ^ n := by
        rcases eq_or_ne B 0 with rfl | hB
        · gcongr; norm_num
        · rw [mul_inv, mul_assoc, inv_mul_cancel₀ hB, mul_one, one_div]

/-- If `‖cₙ‖ ≤ C Bⁿ` and `2B‖σ‖ ≥ 1`, the partial sum `∑_{n < N} σⁿ cₙ` is at most `2C (2B‖σ‖)ᴺ`. -/
theorem norm_sum_pow_smul_le_of_geometric_bound
    {C B : ℝ} {σ : 𝕜} {c : ℕ → E} (hc : ∀ n, ‖c n‖ ≤ C * B ^ n)
    (hx : 1 ≤ 2 * B * ‖σ‖) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, σ ^ n • c n‖ ≤ 2 * C * (2 * B * ‖σ‖) ^ N := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hc 0)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.range N, ‖σ ^ n • c n‖
      ≤ ∑ n ∈ Finset.range N, C * (2 * B * ‖σ‖) ^ N * (1 / 2) ^ n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_smul, norm_pow]
        calc ‖σ‖ ^ n * ‖c n‖ ≤ ‖σ‖ ^ n * (C * B ^ n) := by gcongr; exact hc n
          _ = C * ((2 * B * ‖σ‖) ^ n * (1 / 2) ^ n) := by
            rw [← mul_pow, show 2 * B * ‖σ‖ * (1 / 2) = B * ‖σ‖ by ring]
            ring
          _ ≤ C * ((2 * B * ‖σ‖) ^ N * (1 / 2) ^ n) := by
            gcongr
            exact (Finset.mem_range.1 hn).le
          _ = _ := by ring
    _ = C * (2 * B * ‖σ‖) ^ N * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
        rw [Finset.mul_sum]
    _ ≤ C * (2 * B * ‖σ‖) ^ N * 2 := by gcongr; exact sum_geometric_two_le N
    _ = 2 * C * (2 * B * ‖σ‖) ^ N := by ring

end GeometricBounds

section SummationByParts

open Finset

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [IsBoundedSMul ℝ E]

/-- **The tail of a series with bounded partial sums.** If each partial sum
`∑ k ∈ Icc 1 n, a k` for `K ≤ n` has norm at most `B`, the real weights `w` are nonnegative
and antitone beyond `K`, and the partial sums of `∑ w n • a n` converge to `L`, then the partial
sum up to `K` is within `2 * B * w (K + 1)` of `L`. -/
theorem norm_sub_sum_Icc_smul_le_of_tendsto {a : ℕ → E} {w : ℕ → ℝ} {B : ℝ} {K : ℕ}
    (hw : AntitoneOn w (Set.Ioi K)) (hw₀ : ∀ n, K < n → 0 ≤ w n)
    (ha : ∀ n, K ≤ n → ‖∑ k ∈ Icc 1 n, a k‖ ≤ B) {L : E}
    (hL : Filter.Tendsto (fun M ↦ ∑ n ∈ Icc 1 M, w n • a n) Filter.atTop (nhds L)) :
    ‖L - ∑ n ∈ Icc 1 K, w n • a n‖ ≤ 2 * B * w (K + 1) := by
  refine le_of_tendsto ((hL.sub_const _).norm)
    (Filter.eventually_atTop.mpr ⟨K, fun M hKM ↦ ?_⟩)
  have hIcc (n : ℕ) : Icc 1 n = Ioc 0 n := Icc_add_one_left_eq_Ioc 0 n
  rw [hIcc, hIcc, ← sum_Ioc_consecutive _ (Nat.zero_le K) hKM, add_sub_cancel_left]
  exact norm_sum_Ioc_smul_le (hw.mono Set.Ioc_subset_Ioi_self)
    (hw₀ _ (K.lt_succ_self.trans_le (le_max_left _ _))) (fun n hn _ ↦ ha n hn)

end SummationByParts

variable {K : Type*} [NormedField K]

/-- The geometric series with coefficients `(k + 1)²` sums to `(1 + x) / (1 - x)³`. -/
theorem hasSum_succ_sq_mul_geometric_of_norm_lt_one {x : K} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k : K) + 1) ^ 2 * x ^ k) ((1 + x) / (1 - x) ^ 3) := by
  have H := ((hasSum_sq_mul_geometric_of_norm_lt_one hx).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hx).mul_left 2)).add
    (hasSum_geometric_of_norm_lt_one hx)
  convert H using 1
  · ext k
    ring
  · have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
      have : x = 1 := h.symm
      simp only [this, norm_one, lt_self_iff_false] at hx)
    field_simp
    ring

/-- The geometric series with affine coefficients `a k + b` sums to
`(b + (a - b) x) / (1 - x)²`, in any normed division ring. -/
theorem hasSum_affine_mul_geometric_of_norm_lt_one {D : Type*} [NormedDivisionRing D] {x : D}
    (hx : ‖x‖ < 1) (a b : D) :
    HasSum (fun k : ℕ ↦ (a * k + b) * x ^ k) ((b + (a - b) * x) / (1 - x) ^ 2) := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hx
  convert ((hasSum_coe_mul_geometric_of_norm_lt_one hx).mul_left a).add
    ((hasSum_geometric_of_norm_lt_one hx).mul_left b) using 1
  · ext k
    rw [add_mul, mul_assoc]
  · have hc : (1 - x) * ((1 - x) ^ 2)⁻¹ = (1 - x)⁻¹ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hx1, one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hc]
    noncomm_ring

/-- A power series whose coefficients are `a, b, c, c, …` sums to `a + b z + c z² / (1 - z)` on
the open unit ball of a normed division ring. -/
theorem hasSum_mul_pow_of_eq_add_two {D : Type*} [NormedDivisionRing D] {u : ℕ → D} {c z : D}
    (hz : ‖z‖ < 1) (hu : ∀ n, u (n + 2) = c) :
    HasSum (fun s ↦ u s * z ^ s) (u 0 + u 1 * z + c * z ^ 2 / (1 - z)) := by
  rw [← hasSum_nat_add_iff' 2]
  convert (hasSum_geometric_of_norm_lt_one hz).mul_left (c * z ^ 2) using 1
  · funext n
    rw [hu, mul_assoc, ← pow_add, add_comm]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, div_eq_mul_inv]
    noncomm_ring

/-- A sequence `b, a, a r, a r², …` with `‖r‖ < 1` sums to `b + a (1 - r)⁻¹`, in any normed
division ring. -/
theorem hasSum_of_succ_eq_geometric {D : Type*} [NormedDivisionRing D] {f : ℕ → D} {a b r : D}
    (hr : ‖r‖ < 1) (h0 : f 0 = b) (h : ∀ e, f (e + 1) = a * r ^ e) :
    HasSum f (b + a * (1 - r)⁻¹) := by
  have htail : HasSum (fun e ↦ f (e + 1)) (a * (1 - r)⁻¹) := by
    simpa only [h] using (hasSum_geometric_of_norm_lt_one hr).mul_left a
  simpa only [h0] using htail.zero_add

/-- The geometric series with coefficient and exponent both shifted by one. -/
theorem tsum_natCast_succ_mul_pow_succ (r : K) (hr : ‖r‖ < 1) :
    (∑' d : ℕ, ((d + 1 : ℕ) : K) * r ^ (d + 1)) = r / (1 - r) ^ 2 := by
  calc
    _ = r * ∑' d : ℕ, (((d + 1).choose 1 : ℕ) : K) * r ^ d := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro d
      simp only [Nat.choose_one_right, pow_succ]
      ring
    _ = _ := by rw [tsum_choose_mul_geometric_of_norm_lt_one 1 hr]; ring

/-- The shifted geometric series weighted by `choose (d + 1) 2`. -/
theorem tsum_choose_two_mul_pow_succ (r : K) (hr : ‖r‖ < 1) :
    (∑' d : ℕ, (((d + 1).choose 2 : ℕ) : K) * r ^ (d + 1)) = r ^ 2 / (1 - r) ^ 3 := by
  have ht : Summable (fun d : ℕ ↦ (((d + 1 + 1).choose 2 : ℕ) : K) * r ^ (d + 1 + 1)) := by
    refine ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).summable.mul_right (r ^ 2)).congr ?_
    intro d
    rw [Nat.add_assoc, pow_add]
    ring
  rw [tsum_eq_zero_add' (f := fun d : ℕ ↦ (((d + 1).choose 2 : ℕ) : K) * r ^ (d + 1)) ht]
  simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 2), Nat.cast_zero, zero_mul, zero_add]
  calc
    _ = r ^ 2 * ∑' d : ℕ, (((d + 2).choose 2 : ℕ) : K) * r ^ d := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro d
      rw [Nat.add_assoc, pow_add]
      ring
    _ = _ := by rw [tsum_choose_mul_geometric_of_norm_lt_one 2 hr]; ring

/-- The shifted geometric series weighted by `-choose (d + 2) 2`. -/
theorem tsum_neg_choose_two_mul_pow_succ (r : K) (hr : ‖r‖ < 1) :
    (∑' d : ℕ, -((((d + 1 + 1).choose 2 : ℕ) : K)) * r ^ (d + 1)) =
      -r / (1 - r) ^ 3 := by
  calc
    _ = -r * ∑' d : ℕ, (((d + 2).choose 2 : ℕ) : K) * r ^ d := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro d
      rw [Nat.add_assoc, pow_succ]
      ring
    _ = _ := by rw [tsum_choose_mul_geometric_of_norm_lt_one 2 hr]; ring

/-- The generating function of the complete homogeneous symmetric polynomials
`h_m(x, y) = ∑_{i ≤ m} xⁱ y^{m-i}` in two variables: `∑ h_m(x, y) zᵐ = ((1 - x z)(1 - y z))⁻¹` for
`‖x z‖ < 1` and `‖y z‖ < 1`, over any normed field. -/
theorem hasSum_geom_sum₂_mul_pow {K : Type*} [NormedField K] {x y z : K} (hx : ‖x * z‖ < 1)
    (hy : ‖y * z‖ < 1) :
    HasSum (fun m ↦ (∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i)) * z ^ m)
      ((1 - x * z)⁻¹ * (1 - y * z)⁻¹) := by
  have hf : Summable fun n ↦ ‖(x * z) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hx
  have hg : Summable fun n ↦ ‖(y * z) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hy
  have h := hasSum_sum_range_mul_of_summable_norm' hf
    (hasSum_geometric_of_norm_lt_one hx).summable hg (hasSum_geometric_of_norm_lt_one hy).summable
  rw [(hasSum_geometric_of_norm_lt_one hx).tsum_eq,
    (hasSum_geometric_of_norm_lt_one hy).tsum_eq] at h
  convert h using 2 with m
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hz : z ^ m = z ^ i * z ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [hz, mul_pow, mul_pow]
  ring

/-- The product of finitely many geometric series, indexed by all exponent vectors.
The index type may be empty. -/
theorem hasSum_prod_geometric_of_norm_lt_one {𝕜 ι : Type*} [NormedField 𝕜]
    [Fintype ι] {r : ι → 𝕜} (hr : ∀ i, ‖r i‖ < 1) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, r i ^ α i) (∏ i, (1 - r i)⁻¹) :=
  hasSum_prod_of_summable_norm (fun i ↦ hasSum_geometric_of_norm_lt_one (hr i)) fun i ↦ by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hr i)

/-- A finite product of shifted reciprocal kernels expands into geometric series whenever
in each coordinate the displacement has smaller norm than the denominator. -/
theorem hasSum_prod_geometric_div {𝕜 ι : Type*} [NormedField 𝕜] [Fintype ι]
    {z w : ι → 𝕜} (hw : ∀ i, ‖w i‖ < ‖z i‖) :
    HasSum (fun α : ι → ℕ ↦ ∏ i, (w i / z i) ^ α i / z i)
      (∏ i, (z i - w i)⁻¹) := by
  have hne (i) : z i ≠ 0 := norm_ne_zero_iff.mp
    ((norm_nonneg _).trans_lt (hw i)).ne'
  have hg := hasSum_prod_geometric_of_norm_lt_one (r := fun i ↦ w i / z i)
    (fun i ↦ by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr (hne i))).mpr (hw i))
  have heq (i) : (1 - w i / z i)⁻¹ / z i = (z i - w i)⁻¹ := by
    field_simp [hne i]
  convert hg.mul_right (∏ i, (z i)⁻¹) using 1
  · ext α
    simp only [← Finset.prod_mul_distrib, div_eq_mul_inv]
  · simp only [← Finset.prod_mul_distrib, ← div_eq_mul_inv, heq]

/-- If `∑ₖ ‖c(k)‖ ‖q w‖ᵏ` converges and `‖q‖ < 1`, then the double series
`∑_{n, k ≥ 1} c(k - 1) (qⁿw)ᵏ` behind a Lambert series is summable. -/
theorem _root_.Summable.summable_lambert {R : Type*} [SeminormedRing R] [CompleteSpace R]
    {c : ℕ → R} {q w : R} (hc : Summable fun k ↦ ‖c k‖ * ‖q * w‖ ^ k) (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ c p.2 * (q ^ (p.1 + 1) * w) ^ (p.2 + 1) := by
  have hz (n : ℕ) : ‖q ^ (n + 1) * w‖ ≤ ‖q‖ ^ n * ‖q * w‖ := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [pow_succ, mul_assoc]
      exact norm_mul_le_of_le (norm_pow_le' q hn) le_rfl
  have hc' : Summable fun k ↦ ‖c k‖ * ‖q * w‖ ^ (k + 1) := by
    simpa only [pow_succ, mul_assoc] using hc.mul_right ‖q * w‖
  refine .of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_of_nonneg hc'
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)) fun p ↦ ?_
  calc ‖c p.2 * (q ^ (p.1 + 1) * w) ^ (p.2 + 1)‖
      ≤ ‖c p.2‖ * (‖q‖ ^ p.1 * ‖q * w‖) ^ (p.2 + 1) :=
        norm_mul_le_of_le le_rfl ((norm_pow_le' _ p.2.succ_pos).trans (by gcongr; exact hz _))
    _ ≤ ‖q‖ ^ p.1 * (‖c p.2‖ * ‖q * w‖ ^ (p.2 + 1)) := by
        rw [mul_pow, mul_left_comm]
        gcongr
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le) p.2.succ_ne_zero

/-- **Lambert series.** If `f(z) = ∑_{k ≥ 0} c(k) z^(k + 1)` on the open unit disc and
`∑ₖ ‖c(k)‖ ‖q w‖ᵏ` converges, then `∑_{n ≥ 1} f(qⁿw) = ∑_{k ≥ 1} c(k - 1) qᵏ wᵏ / (1 - qᵏ)`
for `‖q‖ < 1` and `‖q w‖ < 1`. -/
theorem _root_.Summable.hasSum_lambert [CompleteSpace K] {c : ℕ → K} {f : K → K} {q w : K}
    (hc : Summable fun k ↦ ‖c k‖ * ‖q * w‖ ^ k)
    (hf : ∀ z : K, ‖z‖ < 1 → HasSum (fun k ↦ c k * z ^ (k + 1)) (f z))
    (hq : ‖q‖ < 1) (hw : ‖q * w‖ < 1) :
    HasSum (fun k : ℕ ↦ c k * q ^ (k + 1) / (1 - q ^ (k + 1)) * w ^ (k + 1))
      (∑' n : ℕ, f (q ^ (n + 1) * w)) := by
  set F : ℕ × ℕ → K := fun p ↦ c p.2 * (q ^ (p.1 + 1) * w) ^ (p.2 + 1) with hF
  have hs : Summable F := hc.summable_lambert hq
  have hrow (n : ℕ) : HasSum (fun k ↦ F (n, k)) (f (q ^ (n + 1) * w)) :=
    hf _ ((norm_pow_mul_le_norm_pow_mul hq.le w (Nat.le_add_left 1 n)).trans_lt (by rwa [pow_one]))
  have hcol (k : ℕ) :
      HasSum (fun n ↦ F (n, k)) (c k * q ^ (k + 1) / (1 - q ^ (k + 1)) * w ^ (k + 1)) := by
    have hξ : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
    convert (hasSum_geometric_of_norm_lt_one hξ).mul_left (c k * q ^ (k + 1) * w ^ (k + 1))
      using 1
    · funext n
      simp only [hF]
      ring
    · rw [div_eq_mul_inv]
      ring
  have h₁ := hs.hasSum.prod_fiberwise hrow
  have h₂ := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise fun k ↦ hcol k
  rwa [← h₁.tsum_eq] at h₂

/-- Natural-number coefficients bounded by `(k + m).choose m` have summable norms against the
powers of `0 ≤ r < 1`. -/
theorem summable_norm_natCast_mul_pow {a : ℕ → ℕ} (m : ℕ)
    (ha : ∀ k, a k ≤ (k + m).choose m) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) :
    Summable fun k ↦ ‖(a k : K)‖ * r ^ k := by
  refine (summable_choose_mul_geometric_of_norm_lt_one m (r := r)
    (by rwa [Real.norm_of_nonneg hr₀])).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have h : ‖(a k : K)‖ ≤ a k := by simpa using Nat.norm_cast_le (α := K) (a k)
  gcongr
  exact h.trans (by exact_mod_cast ha k)

/-- The geometric weights `(1 - q) qᵏ` average an affine function of `k` to its value at the
mean `q / (1 - q)`: `∑ₖ (1 - q) qᵏ (c k + B) = c q / (1 - q) + B`, for `‖q‖ < 1`. -/
theorem hasSum_one_sub_mul_geometric_mul_affine {q : K} (hq : ‖q‖ < 1) (c B : K) :
    HasSum (fun k : ℕ ↦ (1 - q) * q ^ k * (c * k + B)) (c * q / (1 - q) + B) := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hq
  convert (hasSum_affine_mul_geometric_of_norm_lt_one hq c B).mul_left (1 - q) using 1
  · ext k; ring
  · field_simp
    ring

/-- For `‖d‖ > 1` the shifted geometric series `∑ₘ C d⁻⁽ᵐ⁺¹⁾` sums to `C / (d - 1)`. -/
theorem hasSum_mul_inv_pow_succ_of_one_lt_norm {d : K} (hd : 1 < ‖d‖) (C : K) :
    HasSum (fun m : ℕ ↦ C * d⁻¹ ^ (m + 1)) (C / (d - 1)) := by
  have hd0 : d ≠ 0 := norm_pos_iff.mp (one_pos.trans hd)
  have hd1 : d - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at hd
  have hinv : ‖d⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hd
  convert (hasSum_geometric_of_norm_lt_one hinv).mul_left (C * d⁻¹) using 1
  · ext m
    ring
  · field_simp

variable [CompleteSpace K]

/-- The Lambert series `∑_{n ≥ 1} qⁿw / (1 - qⁿw)² = ∑_{k ≥ 1} k qᵏ wᵏ / (1 - qᵏ)`, for
`‖q w‖ < 1`. -/
theorem hasSum_lambert {q w : K} (hq : ‖q‖ < 1) (hw : ‖q * w‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : K) * q ^ (k + 1) / (1 - q ^ (k + 1)) * w ^ (k + 1))
      (∑' n : ℕ, q ^ (n + 1) * w / (1 - q ^ (n + 1) * w) ^ 2) := by
  refine Summable.hasSum_lambert (c := fun k ↦ ((k + 1 : ℕ) : K))
    (f := fun z ↦ z / (1 - z) ^ 2) (summable_norm_natCast_mul_pow (a := fun k ↦ k + 1) 1
      (fun k ↦ by simp) (norm_nonneg _) hw) (fun z hz ↦ ?_) hq hw
  simpa using (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : K) * z ^ n) 1).mpr
    (hasSum_coe_mul_geometric_of_norm_lt_one hz)

/-- The Lambert series `∑_{n ≥ 1} (qⁿw)² / (1 - qⁿw)³ = ∑_{k ≥ 1} (k choose 2) qᵏ wᵏ / (1 - qᵏ)`,
for `‖q‖ < 1` and `‖q w‖ < 1`. -/
theorem hasSum_lambert_sq_div_pow_three {q w : K} (hq : ‖q‖ < 1) (hw : ‖q * w‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1).choose 2 : K) * q ^ (k + 1) / (1 - q ^ (k + 1)) * w ^ (k + 1))
      (∑' n : ℕ, (q ^ (n + 1) * w) ^ 2 / (1 - q ^ (n + 1) * w) ^ 3) := by
  refine Summable.hasSum_lambert (c := fun k ↦ ((k + 1).choose 2 : K))
    (f := fun z ↦ z ^ 2 / (1 - z) ^ 3) (summable_norm_natCast_mul_pow
      (a := fun k ↦ (k + 1).choose 2) 2 (fun k ↦ Nat.choose_le_choose 2 (by omega))
      (norm_nonneg _) hw) (fun z hz ↦ ?_) hq hw
  rw [← hasSum_nat_add_iff' 1]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one 2 hz).mul_left (z ^ 2) using 1
  · funext k
    rw [show k + 1 + 1 = k + 2 by ring]
    ring
  · simp [div_eq_mul_inv]

/-- The Lambert series `∑_{n ≥ 1} qⁿw / (1 - qⁿw)³ = ∑_{k ≥ 1} (k + 1 choose 2) qᵏ wᵏ / (1 - qᵏ)`,
for `‖q‖ < 1` and `‖q w‖ < 1`. -/
theorem hasSum_lambert_div_pow_three {q w : K} (hq : ‖q‖ < 1) (hw : ‖q * w‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k + 2).choose 2 : K) * q ^ (k + 1) / (1 - q ^ (k + 1)) * w ^ (k + 1))
      (∑' n : ℕ, q ^ (n + 1) * w / (1 - q ^ (n + 1) * w) ^ 3) := by
  refine Summable.hasSum_lambert (c := fun k ↦ ((k + 2).choose 2 : K))
    (f := fun z ↦ z / (1 - z) ^ 3) (summable_norm_natCast_mul_pow
      (a := fun k ↦ (k + 2).choose 2) 2 (fun _ ↦ le_rfl) (norm_nonneg _) hw) (fun z hz ↦ ?_) hq hw
  convert (hasSum_choose_mul_geometric_of_norm_lt_one 2 hz).mul_left z using 1
  · funext k
    ring
  · simp [div_eq_mul_inv]

open Filter Topology in
/-- For `a > 0` and `γ > 1`, `aⁿ γ^{n (n - 1) / 2} / n! → ∞`: the quadratic exponent outgrows
the factorial. -/
theorem tendsto_pow_mul_pow_choose_two_div_factorial_atTop {a γ : ℝ} (ha : 0 < a)
    (hγ : 1 < γ) :
    Tendsto (fun n : ℕ => a ^ n * γ ^ n.choose 2 / n.factorial) atTop atTop := by
  -- The ratio of consecutive terms is `a γⁿ / (n + 1)`.
  have hstep (n : ℕ) : a ^ (n + 1) * γ ^ (n + 1).choose 2 / (n + 1).factorial =
      a ^ n * γ ^ n.choose 2 / n.factorial * (a * γ ^ n / (n + 1)) := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_add, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / γ ^ n) atTop (𝓝 0) := by
    simpa only [pow_one, pow_zero, ← add_div, add_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hγ).add
        (tendsto_pow_const_div_const_pow_of_one_lt 0 hγ)
  refine tendsto_atTop_of_eventually_geom_le one_lt_two ?_
    (Eventually.frequently (Eventually.of_forall fun n => by positivity))
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos ha))] with n hn
  rw [hstep, mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_lt_iff₀ (by positivity)] at hn
  rw [le_div_iff₀ (by positivity)]
  linarith

end TauCeti

end
