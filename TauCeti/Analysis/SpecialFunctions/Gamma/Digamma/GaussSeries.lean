/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.NegNatTopology
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic

/-!
# Gauss' series for digamma

The paired reciprocal series `∑' n, (1 / (n + 1) - 1 / (s + n))` converges absolutely at
every complex point, and outside the nonpositive integers it equals `digamma s + γ`.
Pairing is essential: the two reciprocal series do not converge separately.

The proof first identifies the sum on the positive real axis using the digamma recurrence
and its explicit logarithmic asymptotic. Local uniform convergence extends the identity
through the right half-plane by the identity theorem. Recurrences for the sum and digamma
then extend it to every regular complex point. Telescoping the finite partial sums also yields
the Euler–Gauss limit representation `log (s + N) - ∑_{k ≤ N} (s + k)⁻¹ → digamma s`
(`Complex.tendsto_log_add_sub_sum_inv_add`).

Subtracting Gauss' series at two regular arguments cancels Euler's constant and expresses
`digamma s - digamma w` as the absolutely convergent series
`∑' n, (s - w) / ((w + n) * (s + n))`, for both complex and real arguments.

The series converges uniformly on bounded sets, so on a pole-free disc it can be differentiated
termwise. This gives Gauss' series for the derivative of digamma,
`deriv digamma s = ∑ n, 1 / (s + n) ^ 2` at every regular point (`Complex.hasSum_deriv_digamma`),
from which the series of the higher derivatives of digamma follow.

## References

* [NIST DLMF, equation 5.7.6](https://dlmf.nist.gov/5.7.E6).
* [NIST DLMF, equation 5.15.1](https://dlmf.nist.gov/5.15.E1).
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Theorem 1.2.5.
* T. Tao, [Mathlib PR #43556](https://github.com/leanprover-community/mathlib4/pull/43556),
  for the Gauss series theorem statements.
-/

public section

open Complex Real Filter Set Topology Asymptotics

namespace Complex

private noncomputable def gaussTerm (s : ℂ) (n : ℕ) : ℂ :=
  1 / ((n : ℂ) + 1) - 1 / (s + n)

private theorem gaussTerm_eq {s : ℂ} {n : ℕ} (hsn : s + n ≠ 0) :
    gaussTerm s n = (s - 1) / (((n : ℂ) + 1) * (s + n)) := by
  rw [gaussTerm, div_sub_div _ _ n.cast_add_one_ne_zero hsn]
  ring

private theorem norm_natCast_add_one (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)

/-- Beyond `n ≥ 2R + 1`, the Gauss terms at points of norm at most `R` are bounded by
`2 (R + 1) / n²`. -/
private theorem norm_gaussTerm_le {s : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R) {n : ℕ}
    (hn : 2 * R + 1 ≤ n) : ‖gaussTerm s n‖ ≤ 2 * (R + 1) / (n : ℝ) ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg s).trans hs
  have hn0 : (0 : ℝ) < n := by linarith
  have hnorm : (n : ℝ) - ‖s‖ ≤ ‖s + n‖ := by
    simpa only [Complex.norm_natCast, add_comm] using norm_sub_le_norm_add (n : ℂ) s
  have hlow : (n : ℝ) / 2 ≤ ‖s + n‖ := by linarith
  have hsn : s + n ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnum : ‖s - 1‖ ≤ R + 1 := by
    linarith [norm_sub_le s 1, norm_one (α := ℂ)]
  rw [gaussTerm_eq hsn, norm_div, norm_mul, norm_natCast_add_one]
  have hden : 0 < ((n : ℝ) + 1) * ‖s + n‖ :=
    mul_pos (by linarith) (by linarith)
  apply (div_le_div_iff₀ hden (by positivity : 0 < (n : ℝ) ^ 2)).mpr
  have hprod : (n : ℝ) ^ 2 / 2 ≤ ((n : ℝ) + 1) * ‖s + n‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (n : ℝ) + 1)]
  nlinarith only [mul_le_mul_of_nonneg_right hnum (sq_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ 2 * (R + 1))]

private theorem summable_bound (R : ℝ) : Summable (fun n : ℕ ↦ 2 * (R + 1) / (n : ℝ) ^ 2) :=
  ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left
    (2 * (R + 1))).congr fun n ↦ by ring

private theorem summable_gaussTerm (s : ℂ) : Summable (gaussTerm s) := by
  apply (summable_bound ‖s‖).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop ⌈2 * ‖s‖ + 1⌉₊] with n hn
  exact norm_gaussTerm_le le_rfl (Nat.ceil_le.mp hn)

/-- Gauss' series converges uniformly on every bounded set. -/
private theorem hasSumUniformlyOn_gaussTerm {K : Set ℂ} {R : ℝ} (hK : ∀ s ∈ K, ‖s‖ ≤ R) :
    HasSumUniformlyOn (fun n s ↦ gaussTerm s n) (fun s ↦ ∑' n, gaussTerm s n) K := by
  apply HasSumUniformlyOn.of_norm_le_summable_eventually (summable_bound R)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop ⌈2 * R + 1⌉₊] with n hn s hs
  exact norm_gaussTerm_le (hK s hs) (Nat.ceil_le.mp hn)

private theorem gaussTerm_sum (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (N : ℕ) :
    ∑ n ∈ Finset.range N, gaussTerm s n =
      digamma s + Real.eulerMascheroniConstant + digamma (N + 1) - digamma (s + N) := by
  rw [add_comm (N : ℂ) 1, digamma_apply_add_nat (ne_neg_natCast_of_re_pos (by norm_num)) N,
    digamma_apply_add_nat hs N, digamma_one]
  simp only [gaussTerm, Finset.sum_sub_distrib, add_comm (1 : ℂ), one_div]
  ring

private noncomputable def gaussSeries (s : ℂ) : ℂ :=
  -Real.eulerMascheroniConstant + ∑' n, gaussTerm s n

private theorem hasSumLocallyUniformlyOn_gaussTerm :
    HasSumLocallyUniformlyOn (fun n s ↦ gaussTerm s n)
      (fun s ↦ ∑' n, gaussTerm s n) {s : ℂ | 0 < s.re} := by
  apply hasSumLocallyUniformlyOn_of_forall_compact (isOpen_re_gt 0)
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  exact hasSumUniformlyOn_gaussTerm hR

private theorem differentiableOn_gaussSeries :
    DifferentiableOn ℂ gaussSeries {s : ℂ | 0 < s.re} := by
  have hfinite (N : Finset ℕ) : DifferentiableOn ℂ
      (fun s ↦ ∑ n ∈ N, gaussTerm s n) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.fun_sum
    intro n _
    unfold gaussTerm
    apply DifferentiableOn.sub (by fun_prop)
    apply DifferentiableOn.div (by fun_prop) (by fun_prop)
    intro s hs
    simpa only [ne_eq, add_eq_zero_iff_eq_neg] using ne_neg_natCast_of_re_pos hs n
  exact (hasSumLocallyUniformlyOn_gaussTerm.differentiableOn
    (Eventually.of_forall hfinite) (isOpen_re_gt 0)).const_add _

private theorem tendsto_psi_error :
    Tendsto (fun x : ℝ ↦ digamma (x : ℂ) - Complex.log (x : ℂ)) atTop (𝓝 0) :=
  isBigO_digamma_ofReal_sub_log.trans_tendsto tendsto_inv_atTop_zero

private theorem tendsto_digamma_nat_shift_diff {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ digamma ((N : ℝ) + 1) - digamma ((N : ℝ) + x)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have htx : Tendsto (fun N : ℕ ↦ (N : ℝ) + x) atTop atTop :=
    tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop
  have hlogs : Tendsto (fun N : ℕ ↦ Complex.log (((N : ℝ) + 1) : ℂ) -
      Complex.log (((N : ℝ) + x) : ℂ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1) - Real.log ((N : ℝ) + x)) atTop
        (𝓝 0) := by
      simpa only [Function.comp_def, sub_sub_sub_cancel_right, sub_zero] using
        ((Real.tendsto_log_comp_add_sub_log 1).sub
          (Real.tendsto_log_comp_add_sub_log x)).comp tendsto_natCast_atTop_atTop
    have h := continuous_ofReal.continuousAt.tendsto.comp hr
    convert h using 1
    ext N
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_sub, ofReal_log (by positivity), ofReal_log (by positivity)]
    simp only [Complex.ofReal_add, Complex.ofReal_one]
  have h := ((tendsto_psi_error.comp ht1).sub (tendsto_psi_error.comp htx)).add hlogs
  convert h using 1
  · ext N
    simp only [Function.comp_apply]
    push_cast
    ring
  · simp

private theorem digamma_ofReal_eq_gaussSeries {x : ℝ} (hx : 0 < x) :
    digamma (x : ℂ) = gaussSeries x := by
  have hs := ne_neg_natCast_of_re_pos (by simpa using hx : 0 < (x : ℂ).re)
  have ht : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, gaussTerm x n) atTop
      (𝓝 (digamma (x : ℂ) + Real.eulerMascheroniConstant)) := by
    have h := (tendsto_digamma_nat_shift_diff hx).const_add
      (digamma (x : ℂ) + Real.eulerMascheroniConstant)
    convert h using 1
    · ext N
      rw [gaussTerm_sum (x : ℂ) hs]
      push_cast
      rw [add_comm (x : ℂ) (N : ℂ)]
      ring
    · simp
  have he := tendsto_nhds_unique (summable_gaussTerm _).hasSum.tendsto_sum_nat ht
  dsimp [gaussSeries]
  rw [he]
  ring


private theorem digamma_eq_gaussSeries_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    digamma s = gaussSeries s := by
  let v : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
  have hv : Tendsto v atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa only [v, add_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hn).const_add 1
  have hvc : Tendsto (fun n ↦ (v n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, ofReal_one] using continuous_ofReal.continuousAt.tendsto.comp hv
  have hvp : Tendsto (fun n ↦ (v n : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hvc, Eventually.of_forall fun n ↦ ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have hr := congrArg Complex.re h
    simp only [ofReal_re, one_re, v] at hr
    have hn : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), digamma z = gaussSeries z := by
    apply hvp.frequently
    exact (Eventually.of_forall fun n ↦ digamma_ofReal_eq_gaussSeries
      (show 0 < v n by dsimp [v]; positivity)).frequently
  exact (analyticOnNhd_digamma_re_pos.eqOn_of_preconnected_of_frequently_eq
    (differentiableOn_gaussSeries.analyticOnNhd (isOpen_re_gt 0))
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (1 : ℂ) ∈ {s : ℂ | 0 < s.re})
    hfreq) hs

private theorem tendsto_inv_add_nat (s : ℂ) :
    Tendsto (fun N : ℕ ↦ (s + N)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-‖s‖) tendsto_natCast_atTop_atTop)
  simpa only [add_comm, Complex.norm_natCast, sub_eq_add_neg] using norm_sub_le_norm_add (n : ℂ) s

private theorem gaussSeries_add_one (s : ℂ) :
    gaussSeries (s + 1) = gaussSeries s + s⁻¹ := by
  have hsub := (summable_gaussTerm (s + 1)).sub (summable_gaussTerm s)
  have hfinite (N : ℕ) : ∑ n ∈ Finset.range N, (gaussTerm (s + 1) n - gaussTerm s n) =
      s⁻¹ - (s + N)⁻¹ := by
    have heq (n : ℕ) : gaussTerm (s + 1) n - gaussTerm s n =
        (s + n)⁻¹ - (s + (n + 1 : ℕ))⁻¹ := by
      simp only [gaussTerm, one_div, Nat.cast_add, Nat.cast_one]
      rw [add_right_comm s 1 (n : ℂ)]
      ring
    simp_rw [heq]
    simpa using Finset.sum_range_sub' (fun n : ℕ ↦ (s + n)⁻¹) N
  have ht : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (gaussTerm (s + 1) n - gaussTerm s n)) atTop (𝓝 (s⁻¹)) := by
    simp_rw [hfinite]
    simpa using tendsto_const_nhds.sub (tendsto_inv_add_nat s)
  have hsum : ∑' n, (gaussTerm (s + 1) n - gaussTerm s n) = s⁻¹ :=
    tendsto_nhds_unique hsub.hasSum.tendsto_sum_nat ht
  rw [(summable_gaussTerm (s + 1)).tsum_sub (summable_gaussTerm s)] at hsum
  dsimp [gaussSeries]
  linear_combination hsum

private theorem gaussSeries_add_nat (s : ℂ) (N : ℕ) :
    gaussSeries (s + N) = gaussSeries s + ∑ n ∈ Finset.range N, (s + n)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, gaussSeries_add_one,
      ih, Finset.sum_range_succ]
    ring

private theorem digamma_eq_gaussSeries_regular {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    digamma s = gaussSeries s := by
  let N := ⌈1 - s.re⌉₊
  have hpos : 0 < (s + N).re := by
    simp only [add_re, natCast_re]
    have hN := Nat.le_ceil (1 - s.re)
    dsimp only [N]
    linarith
  have h := digamma_eq_gaussSeries_of_re_pos hpos
  rw [digamma_apply_add_nat hs N, gaussSeries_add_nat s N] at h
  exact add_right_cancel h

/-- The paired summands in Gauss' digamma series form an absolutely convergent complex series
for every `s`. At a pole `s = -m`, the single term `1 / (s + m)` is `0` by convention. -/
theorem summable_gaussSeries (s : ℂ) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) - 1 / (s + n)) := summable_gaussTerm s

/-- Gauss' paired reciprocal series equals complex digamma away from its poles. -/
theorem digamma_eq_gaussSeries {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    digamma s = -Real.eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n)) := by
  simpa only [gaussSeries, gaussTerm] using digamma_eq_gaussSeries_regular hs

/-- The reciprocal-product series `∑' n, (s - w) / ((w + n) * (s + n))` is unconditionally
summable for all complex `s` and `w`. Whenever `s + n ≠ 0` and `w + n ≠ 0` (in particular for
all sufficiently large `n`), this summand equals the termwise Gauss-series difference
`(1 / (n + 1) - 1 / (s + n)) - (1 / (n + 1) - 1 / (w + n))`. -/
theorem summable_sub_div_add_mul_add (s w : ℂ) :
    Summable fun n : ℕ ↦ (s - w) / ((w + n) * (s + n)) := by
  refine ((summable_gaussSeries s).sub (summable_gaussSeries w)).congr_cofinite ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (⌈‖s‖⌉₊ + ⌈‖w‖⌉₊ + 1)] with n hn
  have hnR : (⌈‖s‖⌉₊ : ℝ) + ⌈‖w‖⌉₊ + 1 ≤ n := by exact_mod_cast hn
  have hns : ‖s‖ < (n : ℝ) := by linarith [Nat.le_ceil ‖s‖, Nat.cast_nonneg (α := ℝ) ⌈‖w‖⌉₊]
  have hnw : ‖w‖ < (n : ℝ) := by linarith [Nat.le_ceil ‖w‖, Nat.cast_nonneg (α := ℝ) ⌈‖s‖⌉₊]
  have hs0 : s + n ≠ 0 := fun h ↦ hns.ne' (by simp [add_eq_zero_iff_eq_neg.mp h])
  have hw0 : w + n ≠ 0 := fun h ↦ hnw.ne' (by simp [add_eq_zero_iff_eq_neg.mp h])
  rw [sub_sub_sub_cancel_left, div_sub_div _ _ hw0 hs0]
  ring

/-- Away from the nonpositive integers, `digamma s - digamma w` equals the reciprocal-product
series `∑' n, (s - w) / ((w + n) * (s + n))`. -/
theorem digamma_sub_digamma_eq_tsum {s w : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) :
    digamma s - digamma w = ∑' n : ℕ, (s - w) / ((w + n) * (s + n)) := by
  rw [digamma_eq_gaussSeries hs, digamma_eq_gaussSeries hw,
    add_sub_add_left_eq_sub, ← (summable_gaussSeries s).tsum_sub (summable_gaussSeries w)]
  refine tsum_congr fun n ↦ ?_
  have hs0 : s + n ≠ 0 := fun h ↦ hs n (add_eq_zero_iff_eq_neg.mp h)
  have hw0 : w + n ≠ 0 := fun h ↦ hw n (add_eq_zero_iff_eq_neg.mp h)
  rw [sub_sub_sub_cancel_left, div_sub_div _ _ hw0 hs0]
  ring

private theorem hasDerivAt_gaussTerm {s : ℂ} {n : ℕ} (hsn : s + n ≠ 0) :
    HasDerivAt (fun w ↦ gaussTerm w n) (1 / (s + n) ^ 2) s := by
  have h := (((hasDerivAt_id s).add_const (n : ℂ)).inv hsn).const_sub (1 / ((n : ℂ) + 1))
  simp only [id] at h
  convert h using 1
  · ext w
    simp [gaussTerm]
  · ring

/-- Gauss' series for the derivative of digamma: `ψ′(s) = ∑ₙ 1 / (s + n)²` away from the poles
`s = 0, -1, -2, …`. -/
theorem hasSum_deriv_digamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    HasSum (fun n : ℕ ↦ 1 / (s + n) ^ 2) (deriv digamma s) := by
  -- Differentiate Gauss' series termwise on a ball around `s` free of poles, where it converges
  -- uniformly (Weierstrass).
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (eventually_ne_neg_natCast hs)
  have hsn {w : ℂ} (hw : w ∈ Metric.ball s ε) (n : ℕ) : w + n ≠ 0 := by
    rw [ne_eq, add_eq_zero_iff_eq_neg]
    exact hball hw n
  have hdiff (I : Finset ℕ) :
      DifferentiableOn ℂ (fun w ↦ ∑ n ∈ I, gaussTerm w n) (Metric.ball s ε) :=
    DifferentiableOn.fun_sum fun n _ w hw ↦
      (hasDerivAt_gaussTerm (hsn hw n)).differentiableAt.differentiableWithinAt
  have hU : HasSumUniformlyOn (fun n w ↦ gaussTerm w n) (fun w ↦ ∑' n, gaussTerm w n)
      (Metric.ball s ε) := by
    refine hasSumUniformlyOn_gaussTerm (R := ‖s‖ + ε) fun w hw ↦ ?_
    linarith [norm_le_norm_add_norm_sub' w s, (mem_ball_iff_norm.mp hw).le]
  have hlim := ((hasSumUniformlyOn_iff_tendstoUniformlyOn.mp hU).tendstoLocallyUniformlyOn.deriv
    (Eventually.of_forall hdiff) Metric.isOpen_ball).tendsto_at (Metric.mem_ball_self hε)
  -- Near `s`, Gauss' series is `ψ + γ`, so their derivatives agree at `s`.
  have hsum : deriv (fun w ↦ ∑' n, gaussTerm w n) s = deriv digamma s := by
    have heq : (fun w ↦ ∑' n, gaussTerm w n) =ᶠ[𝓝 s]
        fun w ↦ digamma w + Real.eulerMascheroniConstant := by
      filter_upwards [eventually_ne_neg_natCast hs] with w hw
      rw [digamma_eq_gaussSeries_regular hw, gaussSeries]
      ring
    rw [heq.deriv_eq, deriv_add_const]
  rw [hsum] at hlim
  have hterm (n : ℕ) := hasDerivAt_gaussTerm (hsn (Metric.mem_ball_self hε) n)
  refine hlim.congr fun I ↦ ?_
  rw [Function.comp_apply, deriv_fun_sum fun n _ ↦ (hterm n).differentiableAt]
  exact Finset.sum_congr rfl fun n _ ↦ (hterm n).deriv

private theorem tendsto_log_add_natCast_sub_log (s : ℂ) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - Complex.log (((N : ℝ) + 2 : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hiR : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hi : Tendsto (fun N : ℕ ↦ ((N : ℂ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_ofNat,
      ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp hiR
  let z : ℕ → ℂ := fun N ↦ 1 + (s - 2) * ((N : ℂ) + 2)⁻¹
  have hz : Tendsto z atTop (𝓝 (1 : ℂ)) := by
    simpa only [z, mul_zero, add_zero] using (hi.const_mul (s - 2)).const_add 1
  have hl : Tendsto (fun N : ℕ ↦ Complex.log (z N)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuousAt_clog one_mem_slitPlane).tendsto.comp hz
  have heq (N : ℕ) : s + N = z N * (((N : ℝ) + 2 : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    have hn : (N : ℂ) + 2 ≠ 0 := by
      intro hn
      have h := congrArg Complex.re hn
      simp only [add_re, natCast_re, re_ofNat, zero_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) N]
    field_simp
    ring
  refine hl.congr' ?_
  filter_upwards [hz.eventually_ne one_ne_zero] with N hnz
  rw [heq N, Complex.log_mul_ofReal ((N : ℝ) + 2) (by positivity) (z N) hnz,
    ofReal_log (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2)]
  ring

/-- Euler–Gauss limit representation of the digamma function: for every non-pole `s`
(`∀ n : ℕ, s ≠ -n`), `log (s + N) - ∑_{k ≤ N} (s + k)⁻¹ → ψ(s)` as `N → ∞`. -/
theorem tendsto_log_add_sub_sum_inv_add {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹)
      atTop (𝓝 (digamma s)) := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), gaussTerm s n) atTop
      (𝓝 (digamma s + Real.eulerMascheroniConstant)) := by
    have htsum : ∑' n : ℕ, gaussTerm s n = digamma s + Real.eulerMascheroniConstant := by
      rw [digamma_eq_gaussSeries_regular hs, gaussSeries]
      ring
    simpa only [Function.comp_def, htsum] using
      (summable_gaussTerm s).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hpsi : Tendsto (fun N : ℕ ↦
      digamma (((N : ℝ) + 2 : ℝ) : ℂ) - Complex.log (((N : ℝ) + 2 : ℝ) : ℂ)) atTop (𝓝 0) :=
    tendsto_psi_error.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have h := (((hsum.add (tendsto_log_add_natCast_sub_log s)).sub hpsi).sub_const
    (Real.eulerMascheroniConstant : ℂ))
  convert h using 1
  · ext N
    have hg := gaussTerm_sum s hs (N + 1)
    have hd := digamma_apply_add_nat hs (N + 1)
    rw [Nat.range_succ_eq_Icc_zero] at hd
    have hN2 : (((N + 1 : ℕ) : ℂ) + 1) = (((N : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hN2, hd] at hg
    linear_combination -hg
  · simp

end Complex

namespace Real

private theorem gaussTerm_ofReal_re (x : ℝ) (n : ℕ) :
    (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)).re = 1 / ((n : ℝ) + 1) - 1 / (x + n) := by
  have h : 1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n) =
      ((1 / ((n : ℝ) + 1) - 1 / (x + n) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
      Complex.ofReal_natCast]
  rw [h, Complex.ofReal_re]

/-- The paired summands in Gauss' real digamma series are summable at every real `x`. -/
theorem summable_gaussSeries (x : ℝ) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (x + n) :=
  (Complex.reCLM.summable (Complex.summable_gaussSeries (x : ℂ))).congr fun n ↦ by
    rw [Complex.reCLM_apply, gaussTerm_ofReal_re]

/-- Gauss' paired reciprocal series equals real digamma away from the nonpositive integers. -/
theorem digamma_eq_gaussSeries {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    digamma x = -eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (x + n)) := by
  have h := congrArg Complex.re
    (Complex.digamma_eq_gaussSeries (s := x) fun m hm ↦ hx m (by exact_mod_cast hm))
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    ← Complex.reCLM_apply, Complex.reCLM.map_tsum (Complex.summable_gaussSeries (x : ℂ))] at h
  exact h.trans <| congrArg (-eulerMascheroniConstant + ·) <| tsum_congr fun n ↦ by
    rw [Complex.reCLM_apply, gaussTerm_ofReal_re]

/-- The real reciprocal-product series `(x - y) / ((y + n) * (x + n))` is summable for all
real `x` and `y`. -/
theorem summable_sub_div_add_mul_add (x y : ℝ) :
    Summable fun n : ℕ ↦ (x - y) / ((y + n) * (x + n)) :=
  (Complex.reCLM.summable (Complex.summable_sub_div_add_mul_add (x : ℂ) (y : ℂ))).congr fun n ↦ by
    rw [Complex.reCLM_apply]; norm_cast

/-- Away from the nonpositive integers, `Real.digamma x - Real.digamma y` equals
`∑' n, (x - y) / ((y + n) * (x + n))`. -/
theorem digamma_sub_digamma_eq_tsum {x y : ℝ}
    (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) (hy : ∀ m : ℕ, y ≠ -(m : ℝ)) :
    digamma x - digamma y = ∑' n : ℕ, (x - y) / ((y + n) * (x + n)) := by
  have h := congrArg Complex.re (Complex.digamma_sub_digamma_eq_tsum
    (s := x) (w := y) (fun m hm ↦ hx m (by exact_mod_cast hm))
    (fun m hm ↦ hy m (by exact_mod_cast hm)))
  rw [Complex.digamma_ofReal, Complex.digamma_ofReal, ← Complex.ofReal_sub, Complex.ofReal_re,
    ← Complex.reCLM_apply,
    Complex.reCLM.map_tsum (Complex.summable_sub_div_add_mul_add (x : ℂ) (y : ℂ))] at h
  exact h.trans <| tsum_congr fun n ↦ by rw [Complex.reCLM_apply]; norm_cast

end Real
