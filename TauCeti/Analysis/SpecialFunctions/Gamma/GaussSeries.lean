/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Gauss' series for digamma

The paired reciprocal series `∑' n, (1 / (n + 1) - 1 / (s + n))` converges absolutely at
every complex point, and outside the nonpositive integers it equals `digamma s + γ`
(`Complex.digamma_eq_gaussSeries`, and as a `HasSum` statement `Complex.hasSum_gaussSeries`).
Pairing is essential: the two reciprocal series do not converge separately.

The proof first identifies the sum on the positive real axis using the digamma recurrence
and its explicit logarithmic asymptotic. Local uniform convergence extends the identity
through the right half-plane by the identity theorem. Recurrences for the sum and digamma
then extend it to every regular complex point. Telescoping the finite partial sums also yields
the Euler–Gauss limit representation `log (s + N) - ∑_{k ≤ N} (s + k)⁻¹ → digamma s`
(`Complex.tendsto_log_add_sub_sum_inv_add`).

The series converges uniformly on bounded sets, so on a pole-free disc it can be differentiated
termwise. This gives Gauss' series for the derivative of digamma,
`deriv digamma s = ∑ n, 1 / (s + n) ^ 2` at every regular point (`Complex.hasSum_deriv_digamma`),
from which the series of the higher derivatives of digamma follow.

On the real axis, Gauss' series for the derivative is `ψ′(x) = ∑ₙ 1 / (x + n)²`
(`Real.hasSum_deriv_digamma`), so `ψ′` decreases on `(0, ∞)` (`Real.antitoneOn_deriv_digamma`,
adapted from `trigamma_le_of_le` in `DLMF/Gamma/Inequalities.lean` of
[lean-DLMF](https://github.com/bjbraams/lean-DLMF)).
The difference of two instances of the series is
`ψ(x) - ψ(y) = ∑ₙ (1 / (y + n) - 1 / (x + n))` (`Real.hasSum_digamma_sub_digamma`). Its terms
show that the increments `ψ(x + c) - ψ(x)` with `c ≥ 0` decrease in `x > 0`
(`Real.antitoneOn_digamma_add_sub_digamma`). Hence `ψ(x + 1) - ψ(x + a)`, for `a ≤ 1`, decreases
in both `x` and `a` (`Real.digamma_add_one_sub_digamma_add_le`). At `x = k`, the quantity
`2 (ψ(k + 1) - ψ(k + a))` is the digamma part of the `k`-th coefficient in the logarithmic
connection formula for `₂F₁(a, a; 2a; z)` near `z = 1` (DLMF 15.8.10). That lemma bounds
`ψ(k + 1) - ψ(k + a)` from above uniformly in `k ≥ 1` and `a ≥ a₀`, for any fixed `a₀ ∈ (0, 1]`.
For `x ≥ 1` and `a ∈ [0, 1]` the difference lies in `[0, ψ(2) - ψ(1)] = [0, 1]`
(`Real.abs_digamma_add_one_sub_digamma_add_le`).
Since `ψ′` is positive and decreasing, digamma is Lipschitz on `[c, ∞)` with constant `ψ′(c)`
(`Real.abs_digamma_sub_digamma_le`), which controls the same coefficient as `a` varies.

Integrating the geometric series `(x - 1)⁻¹ = ∑ₙ x ^ (-(n + 1))` against `x⁻¹ - x ^ (-s)` over
`1 < x` termwise turns Gauss' series into Gauss' integral
`ψ(s) + γ = ∫_{x > 1} (x⁻¹ - x ^ (-s)) / (x - 1) dx` for `0 < re s`
(`Complex.digamma_add_eulerMascheroniConstant_eq_integral`), which is DLMF 5.9.16 after the
substitution `x ↦ 1 / x`. The termwise integration is justified by dominated convergence, with
the bound `Complex.norm_inv_sub_cpow_neg_div_sub_one_le` on the integrand, which also gives its
integrability `Complex.integrableOn_inv_sub_cpow_neg_div_sub_one`. The real forms are
`Real.digamma_add_eulerMascheroniConstant_eq_integral` and
`Real.integrableOn_inv_sub_rpow_neg_div_sub_one`. By Euler's reflection formula, the integrals for
`ψ(a)` and `ψ(1 - a)` differ by `-π cot (π a)` (`Real.integral_inv_sub_rpow_neg_div_sub_one_sub`).

## References

* [NIST DLMF, equation 5.7.6](https://dlmf.nist.gov/5.7.E6).
* [NIST DLMF, equation 5.9.16](https://dlmf.nist.gov/5.9.E16).
* [NIST DLMF, equation 5.15.1](https://dlmf.nist.gov/5.15.E1).
* [NIST DLMF, equation 15.8.10](https://dlmf.nist.gov/15.8.E10).
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Theorem 1.2.5.
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.,
  Lemma 5.2.9, for the uniform bound on the connection coefficients.
* T. Tao, [Mathlib PR #43556](https://github.com/leanprover-community/mathlib4/pull/43556),
  for the Gauss series theorem statements.
-/

public section

open Complex Real Filter Set Topology Asymptotics MeasureTheory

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

/-- Gauss' paired reciprocal series sums to `digamma s + γ` away from the poles of digamma. -/
theorem hasSum_gaussSeries {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) - 1 / (s + n))
      (digamma s + Real.eulerMascheroniConstant) := by
  rw [digamma_eq_gaussSeries hs, neg_add_cancel_comm]
  exact (summable_gaussSeries s).hasSum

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
  have hU : HasSumUniformlyOn (fun n w ↦ gaussTerm w n) (fun w ↦ ∑' n, gaussTerm w n)
      (Metric.ball s ε) := by
    refine hasSumUniformlyOn_gaussTerm (R := ‖s‖ + ε) fun w hw ↦ ?_
    linarith [norm_le_norm_add_norm_sub' w s, (mem_ball_iff_norm.mp hw).le]
  have hL := hU.hasSumLocallyUniformlyOn.deriv Metric.isOpen_ball fun n w hw ↦
    (hasDerivAt_gaussTerm (hsn hw n)).differentiableAt.differentiableWithinAt
  -- Near `s`, Gauss' series is `ψ + γ`, so their derivatives agree at `s`.
  have hsum : deriv (fun w ↦ ∑' n, gaussTerm w n) s = deriv digamma s := by
    have heq : (fun w ↦ ∑' n, gaussTerm w n) =ᶠ[𝓝 s]
        fun w ↦ digamma w + Real.eulerMascheroniConstant := by
      filter_upwards [eventually_ne_neg_natCast hs] with w hw
      rw [digamma_eq_gaussSeries_regular hw, gaussSeries]
      ring
    rw [heq.deriv_eq, deriv_add_const]
  have hterm (n : ℕ) : deriv (fun w ↦ gaussTerm w n) s = 1 / (s + n) ^ 2 :=
    (hasDerivAt_gaussTerm (hsn (Metric.mem_ball_self hε) n)).deriv
  simpa only [hterm, hsum] using hL.hasSum (Metric.mem_ball_self hε)

private theorem tendsto_log_add_natCast_sub_log (s : ℂ) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - Complex.log (((N : ℝ) + 2 : ℝ) : ℂ))
      atTop (𝓝 0) := by
  refine (((Complex.tendsto_log_add_sub_log (s - 2) Real.pi_pos).comp
    (Complex.tendsto_ofReal_atTop_cobounded_sector le_rfl)).comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).congr fun N ↦ ?_
  simp only [Function.comp_apply]
  congr 2
  push_cast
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

/-- On `1 ≤ x`, the integrand `(x⁻¹ - x ^ (-s)) / (x - 1)` of Gauss' integral for digamma is
at most `‖s - 1‖ (2 / m) x ^ (-1 - m / 2)` in norm, for every `0 < m ≤ 1` with `m ≤ re s`. At
`x = 1` the integrand is `0 / 0 = 0` by convention. -/
theorem norm_inv_sub_cpow_neg_div_sub_one_le {s : ℂ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hms : m ≤ s.re) {x : ℝ} (hx : 1 ≤ x) :
    ‖((x : ℂ)⁻¹ - (x : ℂ) ^ (-s)) / ((x : ℂ) - 1)‖ ≤ ‖s - 1‖ * (2 / m) * x ^ (-1 - m / 2) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [ofReal_one, sub_self, div_zero, norm_zero]
    positivity
  have hx0 : 0 < x := one_pos.trans hx
  have hx1 : 0 < x - 1 := sub_pos.2 hx
  have hlip := norm_ofReal_cpow_sub_ofReal_cpow_le hx.le (z := -1) (w := -s) (M := -m)
    (by simp; linarith) (by simp; linarith)
  rw [show (-1 : ℂ) - -s = s - 1 by ring, cpow_neg_one] at hlip
  -- `log x ≤ (2 / m) x ^ (m / 2 - 1) (x - 1)`, from `log (x ^ (m / 2)) ≤ x ^ (m / 2) - 1`
  have hlog : Real.log x ≤ 2 / m * (x ^ (m / 2 - 1) * (x - 1)) := by
    have h1 : m / 2 * Real.log x ≤ x ^ (m / 2) - 1 := by
      rw [← Real.log_rpow hx0]
      exact Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
    have h2 : x ^ (m / 2 - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
    have h3 : x ^ (m / 2 - 1) * x = x ^ (m / 2) := by
      rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
    have key : m / 2 * Real.log x ≤ x ^ (m / 2 - 1) * (x - 1) := by nlinarith
    calc Real.log x = 2 / m * (m / 2 * Real.log x) := by field_simp
      _ ≤ 2 / m * (x ^ (m / 2 - 1) * (x - 1)) := mul_le_mul_of_nonneg_left key (by positivity)
  have hden : ‖(x : ℂ) - 1‖ = x - 1 := by
    norm_cast
    exact Real.norm_of_nonneg hx1.le
  rw [norm_div, hden, div_le_iff₀ hx1]
  calc ‖(x : ℂ)⁻¹ - (x : ℂ) ^ (-s)‖ ≤ Real.log x * x ^ (-m) * ‖s - 1‖ := hlip
    _ ≤ 2 / m * (x ^ (m / 2 - 1) * (x - 1)) * x ^ (-m) * ‖s - 1‖ := by gcongr
    _ = ‖s - 1‖ * (2 / m) * x ^ (-1 - m / 2) * (x - 1) := by
        rw [show x ^ (-1 - m / 2) = x ^ (m / 2 - 1) * x ^ (-m) by
          rw [← Real.rpow_add hx0]
          congr 1
          ring]
        ring

/-- For `0 < re s`, the integrand `(x⁻¹ - x ^ (-s)) / (x - 1)` of Gauss' integral for digamma is
integrable on `(1, ∞)`. -/
theorem integrableOn_inv_sub_cpow_neg_div_sub_one {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ ((x : ℂ)⁻¹ - (x : ℂ) ^ (-s)) / ((x : ℂ) - 1)) (Ioi 1) := by
  have hm : 0 < min 1 s.re := lt_min one_pos hs
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -1 - min 1 s.re / 2)
    (by linarith) one_pos).const_mul (‖s - 1‖ * (2 / min 1 s.re)))
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_inv_sub_cpow_neg_div_sub_one_le hm (min_le_left _ _) (min_le_right _ _) hx.le

/-- Truncating the geometric series `(x - 1)⁻¹ = ∑ₙ x ^ (-(n + 1))` after `N` terms:
`(1 - x⁻¹ ^ N) (x⁻¹ - x ^ (-s)) / (x - 1) = ∑_{n < N} (x ^ (-(n + 2)) - x ^ (-(s + n + 1)))`. -/
private theorem one_sub_inv_pow_mul_eq_sum {s : ℂ} {x : ℝ} (hx : 1 < x) (N : ℕ) :
    (1 - (x : ℂ)⁻¹ ^ N) * (((x : ℂ)⁻¹ - (x : ℂ) ^ (-s)) / ((x : ℂ) - 1)) =
      ∑ n ∈ Finset.range N, ((x : ℂ) ^ (-((n : ℂ) + 2)) - (x : ℂ) ^ (-(s + n + 1))) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans hx).ne'
  have hx1 : (x : ℂ) - 1 ≠ 0 := by
    norm_cast
    linarith
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih,
      show -((N : ℂ) + 2) = -(N : ℂ) + -1 + -1 by ring,
      show -(s + N + 1) = -s + -(N : ℂ) + -1 by ring]
    simp only [cpow_add _ _ hx0, cpow_neg, cpow_natCast, cpow_one, inv_pow]
    field_simp
    ring

/-- Gauss' integral for the digamma function: for `0 < re s`,
`ψ(s) + γ = ∫_{x > 1} (x⁻¹ - x ^ (-s)) / (x - 1) dx`. The substitution `x ↦ 1 / x` turns it
into the more familiar form `ψ(s) + γ = ∫₀¹ (1 - t ^ (s - 1)) / (1 - t) dt` of DLMF 5.9.16. -/
theorem digamma_add_eulerMascheroniConstant_eq_integral {s : ℂ} (hs : 0 < s.re) :
    digamma s + Real.eulerMascheroniConstant =
      ∫ x in Ioi (1 : ℝ), ((x : ℂ)⁻¹ - (x : ℂ) ^ (-s)) / ((x : ℂ) - 1) := by
  set h := fun x : ℝ ↦ ((x : ℂ)⁻¹ - (x : ℂ) ^ (-s)) / ((x : ℂ) - 1)
  have hint := integrableOn_inv_sub_cpow_neg_div_sub_one hs
  -- the partial sums of Gauss' series converge to `ψ(s) + γ`
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (s + n)))
      atTop (𝓝 (digamma s + Real.eulerMascheroniConstant)) := by
    rw [digamma_eq_gaussSeries (ne_neg_natCast_of_re_pos hs), neg_add_cancel_comm]
    exact (summable_gaussSeries s).hasSum.tendsto_sum_nat
  -- the `N`-th partial sum is the integral of `(1 - x⁻¹ ^ N) h`
  have hpart (N : ℕ) : ∫ x in Ioi (1 : ℝ), (1 - (x : ℂ)⁻¹ ^ N) * h x =
      ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (s + n)) := by
    have hre₁ (n : ℕ) : (-((n : ℂ) + 2)).re < -1 := by simp; linarith [n.cast_nonneg (α := ℝ)]
    have hre₂ (n : ℕ) : (-(s + n + 1)).re < -1 := by simp; linarith [n.cast_nonneg (α := ℝ)]
    have hi₁ (n : ℕ) := integrableOn_Ioi_cpow_of_lt (hre₁ n) one_pos
    have hi₂ (n : ℕ) := integrableOn_Ioi_cpow_of_lt (hre₂ n) one_pos
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ one_sub_inv_pow_mul_eq_sum hx N,
      integral_finsetSum (f := fun (n : ℕ) (x : ℝ) ↦
        (x : ℂ) ^ (-((n : ℂ) + 2)) - (x : ℂ) ^ (-(s + n + 1))) _
        fun n _ ↦ (hi₁ n).sub (hi₂ n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_sub (hi₁ n) (hi₂ n), integral_Ioi_cpow_of_lt (hre₁ n) one_pos,
      integral_Ioi_cpow_of_lt (hre₂ n) one_pos]
    simp only [ofReal_one, one_cpow]
    congr 1 <;> rw [← neg_div_neg_eq] <;> ring
  -- dominated convergence, with `‖1 - x⁻¹ ^ N‖ ≤ 1` and `x⁻¹ ^ N → 0`
  have hlim : Tendsto (fun N : ℕ ↦ ∫ x in Ioi (1 : ℝ), (1 - (x : ℂ)⁻¹ ^ N) * h x) atTop
      (𝓝 (∫ x in Ioi (1 : ℝ), h x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖)
      (fun N ↦ (Measurable.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable)
      hint.norm (fun N ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := one_pos.trans hx
      have hq : (1 : ℂ) - (x : ℂ)⁻¹ ^ N = ((1 - x⁻¹ ^ N : ℝ) : ℂ) := by push_cast; ring
      have hq0 : 0 ≤ x⁻¹ ^ N := by positivity
      have hq1 : x⁻¹ ^ N ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx.le)
      rw [norm_mul, hq, norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hq : ‖(x : ℂ)⁻¹‖ < 1 := by
        rw [norm_inv, norm_real, Real.norm_of_nonneg (one_pos.trans hx).le]
        exact inv_lt_one_of_one_lt₀ hx
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_sub 1).mul_const (h x)
  exact tendsto_nhds_unique hsum (hlim.congr hpart)

end Complex

namespace Real

/-- Gauss' series for a difference of real digamma values:
`ψ(x) - ψ(y) = ∑ₙ (1 / (y + n) - 1 / (x + n))` at regular real points `x` and `y`. -/
theorem hasSum_digamma_sub_digamma {x y : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ))
    (hy : ∀ m : ℕ, y ≠ -(m : ℝ)) :
    HasSum (fun n : ℕ ↦ 1 / (y + n) - 1 / (x + n)) (digamma x - digamma y) := by
  have hc {z : ℝ} (hz : ∀ m : ℕ, z ≠ -(m : ℝ)) : ∀ m : ℕ, (z : ℂ) ≠ -(m : ℂ) := fun m hm ↦
    hz m (by exact_mod_cast hm)
  rw [← Complex.hasSum_ofReal]
  have h := (Complex.summable_gaussSeries x).hasSum.sub (Complex.summable_gaussSeries y).hasSum
  have hxs := Complex.digamma_eq_gaussSeries (hc hx)
  have hys := Complex.digamma_eq_gaussSeries (hc hy)
  rw [Complex.digamma_ofReal] at hxs hys
  convert h using 1
  · ext n
    push_cast
    ring
  · push_cast
    linear_combination hxs - hys

/-- The increments of real digamma over intervals of a fixed length `c ≥ 0` decrease along the
positive real axis: `x ↦ ψ(x + c) - ψ(x)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_digamma_add_sub_digamma {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (fun x ↦ digamma (x + c) - digamma x) (Ioi 0) := by
  intro x hx x' hx' hxx'
  rw [mem_Ioi] at hx hx'
  refine hasSum_le (fun n ↦ ?_)
    (hasSum_digamma_sub_digamma
      (ne_neg_natCast_of_pos (by linarith : 0 < x' + c)) (ne_neg_natCast_of_pos hx'))
    (hasSum_digamma_sub_digamma
      (ne_neg_natCast_of_pos (by linarith : 0 < x + c)) (ne_neg_natCast_of_pos hx))
  -- Each term is `1 / t - 1 / (t + c) = c / (t (t + c))` with `t = x + n`, antitone in `t`.
  have e {t : ℝ} (ht : 0 < t) : 1 / t - 1 / (t + c) = c / (t * (t + c)) := by
    field_simp
    ring
  have hxn : 0 < x + n := by positivity
  rw [add_right_comm x' c, add_right_comm x c, e (hxn.trans_le (by linarith)), e hxn]
  gcongr

/-- The digamma difference `ψ(x + 1) - ψ(x + a)` decreases in both `x` and `a`: it can only drop
when `(x, a)` increases to `(x', a')`, provided `x + a > 0` and `a ≤ 1`. In particular, for
`1 ≤ x` and `b ≤ a` with `0 < b ≤ 1`, it is at most `ψ(2) - ψ(1 + b)`. -/
theorem digamma_add_one_sub_digamma_add_le {x x' a a' : ℝ} (hxa : 0 < x + a) (ha : a ≤ 1)
    (hx : x ≤ x') (haa : a ≤ a') :
    digamma (x' + 1) - digamma (x' + a') ≤ digamma (x + 1) - digamma (x + a) := by
  -- Lower `a'` to `a`, then move the increment over `[· , · + (1 - a)]` from `x' + a` to `x + a`.
  have h₁ : digamma (x' + a) ≤ digamma (x' + a') :=
    monotoneOn_digamma (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
  have h₂ := antitoneOn_digamma_add_sub_digamma (c := 1 - a) (by linarith)
    (mem_Ioi.2 hxa) (mem_Ioi.2 (by linarith : 0 < x' + a)) (by linarith)
  simp only [add_add_sub_cancel] at h₂
  linarith

/-- For `1 ≤ x` and `0 ≤ a ≤ 1`, the digamma difference satisfies `|ψ(x + 1) - ψ(x + a)| ≤ 1`; in
fact `0 ≤ ψ(x + 1) - ψ(x + a) ≤ ψ(2) - ψ(1) = 1`. -/
theorem abs_digamma_add_one_sub_digamma_add_le {a x : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hx : 1 ≤ x) : |digamma (x + 1) - digamma (x + a)| ≤ 1 := by
  have hmono : digamma (x + a) ≤ digamma (x + 1) :=
    monotoneOn_digamma (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
  -- At `(x, a) = (1, 0)` the difference is `ψ(2) - ψ(1) = 1`.
  have hle : digamma (x + 1) - digamma (x + a) ≤ digamma (1 + 1) - digamma (1 + 0) :=
    digamma_add_one_sub_digamma_add_le (by norm_num) (by norm_num) hx ha₀
  have h2 : digamma (1 + 1) = digamma (1 + 0) + 1 := by
    rw [add_zero, digamma_apply_add_one (ne_neg_natCast_of_pos one_pos), div_one]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Gauss' series for the derivative of real digamma: `ψ′(x) = ∑ₙ 1 / (x + n)²` at every regular
real point `x`. -/
theorem hasSum_deriv_digamma {x : ℝ} (hx : ∀ m : ℕ, x ≠ -(m : ℝ)) :
    HasSum (fun n : ℕ ↦ 1 / (x + n) ^ 2) (deriv digamma x) := by
  have h := Complex.hasSum_deriv_digamma (s := x) fun m hm ↦ hx m (by exact_mod_cast hm)
  have e := TauCeti.iteratedDeriv_digamma_ofReal 1 (x := x) fun m ↦ hx m
  rw [iteratedDeriv_one, iteratedDeriv_one] at e
  rw [e] at h
  rw [← Complex.hasSum_ofReal]
  push_cast
  exact h

/-- The derivative of real digamma decreases along the positive real axis: `ψ′` is antitone on
`(0, ∞)`. -/
theorem antitoneOn_deriv_digamma : AntitoneOn (deriv digamma) (Ioi 0) := by
  intro x hx y hy hxy
  rw [mem_Ioi] at hx hy
  refine hasSum_le (fun n ↦ ?_) (hasSum_deriv_digamma (ne_neg_natCast_of_pos hy))
    (hasSum_deriv_digamma (ne_neg_natCast_of_pos hx))
  gcongr

/-- Real digamma is Lipschitz on `[c, ∞)`, for `c > 0`, with constant `ψ′(c)`:
`|ψ(x) - ψ(y)| ≤ ψ′(c) |x - y|` whenever `c ≤ x` and `c ≤ y`. -/
theorem abs_digamma_sub_digamma_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |digamma x - digamma y| ≤ deriv digamma c * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := digamma) (s := Ici c)
    (fun z hz ↦ differentiableAt_digamma (ne_neg_natCast_of_pos (hc.trans_le hz)))
    (fun z hz ↦ by
      rw [norm_of_nonneg (deriv_digamma_pos (ne_neg_natCast_of_pos (hc.trans_le hz))).le]
      exact antitoneOn_deriv_digamma hc (hc.trans_le hz) hz)
    (convex_Ici c) hy hx
  simpa only [norm_eq_abs] using h

/-- On the positive real axis, the derivative of digamma satisfies `ψ′(x + 1) ≤ 1/x`. -/
theorem deriv_digamma_add_one_le {x : ℝ} (hx : 0 < x) :
    deriv digamma (x + 1) ≤ 1 / x := by
  rw [← (hasSum_deriv_digamma (ne_neg_natCast_of_pos (by linarith : 0 < x + 1))).tsum_eq]
  refine Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) fun N ↦ ?_
  have htel := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (x + n)) N
  have hle (n : ℕ) : 1 / (x + 1 + n) ^ 2 ≤
      1 / (x + n) - 1 / (x + ((n + 1 : ℕ) : ℝ)) := by
    have hdiff : 1 / (x + n) - 1 / (x + ((n + 1 : ℕ) : ℝ)) =
        1 / ((x + n) * (x + 1 + n)) := by
      push_cast
      field_simp
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine (Finset.sum_le_sum fun n _ ↦ hle n).trans ?_
  rw [htel, Nat.cast_zero, add_zero]
  have : (0 : ℝ) ≤ 1 / (x + N) := by positivity
  linarith

/-- The derivative of real digamma tends to zero at positive infinity. -/
theorem tendsto_deriv_digamma_atTop : Tendsto (deriv digamma) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id))
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (deriv_digamma_pos (ne_neg_natCast_of_pos (zero_lt_one.trans hx))).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simpa only [Function.comp_apply, id_eq, ← sub_eq_add_neg, sub_add_cancel, one_div] using
      deriv_digamma_add_one_le (sub_pos.mpr hx)

/-- At a real exponent the integrand of Gauss' integral for digamma is real. -/
private theorem ofReal_inv_sub_rpow_neg_div_sub_one (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (((x⁻¹ - x ^ (-a)) / (x - 1) : ℝ) : ℂ) =
      ((x : ℂ)⁻¹ - (x : ℂ) ^ (-(a : ℂ))) / ((x : ℂ) - 1) := by
  simp only [ofReal_div, ofReal_sub, ofReal_inv, ofReal_one, ofReal_cpow hx, ofReal_neg]

/-- For `0 < a`, the integrand `(x⁻¹ - x ^ (-a)) / (x - 1)` of Gauss' integral for real digamma is
integrable on `(1, ∞)`. -/
theorem integrableOn_inv_sub_rpow_neg_div_sub_one {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ (x⁻¹ - x ^ (-a)) / (x - 1)) (Ioi 1) := by
  have h := Complex.integrableOn_inv_sub_cpow_neg_div_sub_one (s := (a : ℂ)) (by simpa using ha)
  refine IntegrableOn.congr_fun h.re (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
  rw [← ofReal_inv_sub_rpow_neg_div_sub_one a (zero_le_one.trans hx.le)]
  exact ofReal_re _

/-- Gauss' integral for real digamma: for `0 < a`,
`ψ(a) + γ = ∫_{x > 1} (x⁻¹ - x ^ (-a)) / (x - 1) dx`. -/
theorem digamma_add_eulerMascheroniConstant_eq_integral {a : ℝ} (ha : 0 < a) :
    digamma a + eulerMascheroniConstant =
      ∫ x in Ioi (1 : ℝ), (x⁻¹ - x ^ (-a)) / (x - 1) := by
  apply ofReal_injective
  rw [ofReal_add, ← Complex.digamma_ofReal,
    Complex.digamma_add_eulerMascheroniConstant_eq_integral (by simpa using ha),
    ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦
    (ofReal_inv_sub_rpow_neg_div_sub_one a (zero_le_one.trans hx.le)).symm

/-- For `0 < a < 1` the difference of Gauss' integrals for `ψ(a)` and `ψ(1 - a)` is
`-π cot (π a)`, by Euler's reflection formula. -/
theorem integral_inv_sub_rpow_neg_div_sub_one_sub {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (∫ x in Ioi (1 : ℝ), (x⁻¹ - x ^ (-a)) / (x - 1)) -
      ∫ x in Ioi (1 : ℝ), (x⁻¹ - x ^ (-(1 - a))) / (x - 1) = -(π * cot (π * a)) := by
  have h := Complex.digamma_one_sub (s := (a : ℂ)) fun n hn ↦
    TauCeti.ne_intCast_of_mem_Ioo_zero_one ⟨ha, ha1⟩ n (by exact_mod_cast hn)
  rw [← digamma_add_eulerMascheroniConstant_eq_integral ha,
    ← digamma_add_eulerMascheroniConstant_eq_integral (sub_pos.2 ha1)]
  apply ofReal_injective
  push_cast [← Complex.digamma_ofReal]
  rw [h]
  ring

end Real
