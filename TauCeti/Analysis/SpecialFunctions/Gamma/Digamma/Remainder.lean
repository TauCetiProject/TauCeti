/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Explicit remainders of the digamma and trigamma series

On the right half-plane `0 < re z`, Gauss' series
`ψ(z) = -γ + ∑ₙ (1 / (n + 1) - 1 / (z + n))` (`Complex.hasSum_gaussSeries`) and
`ψ′(z) = ∑ₙ 1 / (z + n)²` (`Complex.hasSum_deriv_digamma`) have explicit remainders: for every
`N ≥ 1`,

* `‖ψ(z) - D_N(z)‖ ≤ ‖z - 1‖ / N`, where `D_N(z) = -γ + ∑_{n<N} (1/(n+1) - 1/(z+n))`
  (`Complex.norm_digamma_sub_sum_range_le`);
* `‖ψ′(z) - T_N(z)‖ ≤ 1 / (N - 1 + re z)`, where `T_N(z) = ∑_{n<N} 1/(z+n)²`
  (`Complex.norm_deriv_digamma_sub_sum_range_le`).

With `a = min 1 (re z)`, both bounds imply the forms `‖z - 1‖ / (N - 1 + a)` and `1 / (N - 1 + a)`
in which they are used for numerical enclosures of the gamma factors of Dedekind zeta functions,
since `N - 1 + a ≤ N` and `N - 1 + a ≤ N - 1 + re z`. The digamma bound depends on `z` only
through `‖z - 1‖`, and the trigamma bound only through a lower bound for `re z`, so the partial
sums converge uniformly on `{0 < re z, ‖z - 1‖ ≤ C}` for digamma and on `{a₀ ≤ re z}`, `a₀ > 0`,
for trigamma (`Complex.tendstoUniformlyOn_sum_range_digamma`,
`Complex.tendstoUniformlyOn_sum_range_deriv_digamma`).

The remainders are the tails of the two series. For `m ≥ 1` the terms are
`(z - 1) / ((m + 1) (z + m))` and `1 / (z + m)²`, and `‖z + m‖ ≥ m + re z`, so they are at most
`‖z - 1‖ (1 / m - 1 / (m + 1))`, which telescopes from `m = N` to `‖z - 1‖ / N`, and
`1 / (m + re z)²`. The tail `∑_{m ≥ N} 1 / (m + x)²` is the real trigamma value `ψ′(N + x)`, at
most `1 / (N - 1 + x)` (`Real.deriv_digamma_add_one_le`).

Finally, monotonicity of real digamma gives the signs of the logarithmic derivatives of the
archimedean gamma factors on `(0, 2]`: `ψ(σ / 2) < log π` and `ψ(σ) < log (2π)` for
`0 < σ ≤ 2` (`Real.digamma_half_lt_log_pi`, `Real.digamma_lt_log_two_mul_pi`).

## References

* [NIST DLMF, equation 5.7.6](https://dlmf.nist.gov/5.7.E6) and
  [equation 5.15.1](https://dlmf.nist.gov/5.15.E1), the two series.
-/

public section

open Filter Finset Set Topology

namespace Complex

/-- `‖z + m‖ ≥ m + re z`. -/
private theorem natCast_add_re_le_norm (z : ℂ) (m : ℕ) : (m : ℝ) + z.re ≤ ‖z + m‖ := by
  have := re_le_norm (z + m)
  simp only [add_re, natCast_re] at this
  linarith

/-- For `m ≥ 1` and `0 ≤ re z`, the `m`-th term of Gauss' digamma series is at most
`‖z - 1‖ (1 / m - 1 / (m + 1))`. -/
private theorem norm_gaussTerm_le_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) {m : ℕ} (hm : 1 ≤ m) :
    ‖1 / ((m : ℂ) + 1) - 1 / (z + m)‖ ≤ ‖z - 1‖ * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hre : (m : ℝ) ≤ ‖z + m‖ := by linarith [natCast_add_re_le_norm z m]
  have hzm : z + m ≠ 0 := norm_pos_iff.mp (hm0.trans_le hre)
  have hm1 : (m : ℂ) + 1 ≠ 0 := m.cast_add_one_ne_zero
  have hnorm1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using norm_natCast (m + 1)
  have htel : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m + 1) * m) := by
    field_simp
    ring
  rw [div_sub_div _ _ hm1 hzm, one_mul, mul_one,
    show z + m - ((m : ℂ) + 1) = z - 1 by ring, norm_div, norm_mul, hnorm1, htel, mul_one_div]
  gcongr

/-- For `0 < re z`, the `m`-th term of Gauss' trigamma series is at most `1 / (m + re z)²`. -/
private theorem norm_one_div_add_sq_le {z : ℂ} (hz : 0 < z.re) (m : ℕ) :
    ‖1 / (z + m) ^ 2‖ ≤ 1 / ((m : ℝ) + z.re) ^ 2 := by
  rw [norm_div, norm_one, norm_pow]
  have := natCast_add_re_le_norm z m
  gcongr

/-- The telescoping series `∑ₙ (1 / (n + N) - 1 / (n + N + 1))` sums to `1 / N`. -/
private theorem hasSum_one_div_sub_one_div_add_one {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun n : ℕ ↦ 1 / (((n + N : ℕ) : ℝ)) - 1 / (((n + N : ℕ) : ℝ) + 1)) (1 / N) := by
  set f : ℕ → ℝ := fun n ↦ 1 / ((n + N : ℕ) : ℝ)
  have hf : (fun n : ℕ ↦ 1 / (((n + N : ℕ) : ℝ)) - 1 / (((n + N : ℕ) : ℝ) + 1)) =
      fun n ↦ f n - f (n + 1) := by
    ext n
    simp only [f]
    push_cast
    ring_nf
  have hpos (n : ℕ) : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + N)
  rw [hf, hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr
    (one_div_le_one_div_of_le (hpos n) (by exact_mod_cast (by omega : n + N ≤ n + 1 + N))))]
  simp only [sum_range_sub']
  have hf0 : f 0 = 1 / N := by simp [f]
  rw [← hf0, ← sub_zero (f 0)]
  refine tendsto_const_nhds.sub ?_
  simpa only [f, Nat.cast_add, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (N : ℝ) tendsto_natCast_atTop_atTop)

/-- For `x > 0` and `N ≥ 1`, the series `∑ₙ 1 / ((n + N) + x)²` sums to `ψ′(N + x)`, which is at
most `1 / (N - 1 + x)`. -/
private theorem hasSum_one_div_nat_add_sq_le {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun n : ℕ ↦ 1 / (((n + N : ℕ) : ℝ) + x) ^ 2) (deriv Real.digamma (N + x)) ∧
      deriv Real.digamma (N + x) ≤ 1 / ((N : ℝ) - 1 + x) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · refine (Real.hasSum_deriv_digamma
      (Real.ne_neg_natCast_of_pos (by positivity : (0 : ℝ) < N + x))).congr_fun fun n ↦ ?_
    push_cast
    ring_nf
  · have h := Real.deriv_digamma_add_one_le (x := (N : ℝ) - 1 + x) (by linarith)
    rwa [show (N : ℝ) - 1 + x + 1 = N + x by ring] at h

/-- **The digamma remainder.** For `0 < re z` and `N ≥ 1`, the partial sum
`D_N(z) = -γ + ∑_{n<N} (1/(n+1) - 1/(z+n))` of Gauss' series is within `‖z - 1‖ / N` of `ψ(z)`.
In particular it is within `‖z - 1‖ / (N - 1 + a)` for every `0 < a ≤ 1`. -/
theorem norm_digamma_sub_sum_range_le {z : ℂ} (hz : 0 < z.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖digamma z - (-(Real.eulerMascheroniConstant : ℂ) +
        ∑ n ∈ range N, (1 / ((n : ℂ) + 1) - 1 / (z + n)))‖ ≤ ‖z - 1‖ / N := by
  -- The remainder is the tail of Gauss' series from `N` on.
  have htail := (hasSum_nat_add_iff' N).mpr (hasSum_gaussSeries (ne_neg_natCast_of_re_pos hz))
  have hrem : digamma z - (-(Real.eulerMascheroniConstant : ℂ) +
      ∑ n ∈ range N, (1 / ((n : ℂ) + 1) - 1 / (z + n))) =
      digamma z + Real.eulerMascheroniConstant -
        ∑ n ∈ range N, (1 / ((n : ℂ) + 1) - 1 / (z + n)) := by ring
  rw [hrem, ← mul_one_div]
  refine htail.norm_le_of_bounded ((hasSum_one_div_sub_one_div_add_one hN).mul_left _)
    fun n ↦ ?_
  simpa only [Nat.cast_add] using norm_gaussTerm_le_of_re_nonneg hz.le (by omega : 1 ≤ n + N)

/-- **The trigamma remainder.** For `0 < re z` and `N ≥ 1`, the partial sum
`T_N(z) = ∑_{n<N} 1/(z+n)²` of Gauss' series for `ψ′` is within `1 / (N - 1 + re z)` of `ψ′(z)`.
In particular it is within `1 / (N - 1 + a)` for every `0 < a ≤ re z`. -/
theorem norm_deriv_digamma_sub_sum_range_le {z : ℂ} (hz : 0 < z.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖deriv digamma z - ∑ n ∈ range N, 1 / (z + n) ^ 2‖ ≤ 1 / ((N : ℝ) - 1 + z.re) := by
  -- The remainder is the tail of Gauss' series from `N` on, dominated by the real series at
  -- `re z`.
  have htail := (hasSum_nat_add_iff' N).mpr (hasSum_deriv_digamma (ne_neg_natCast_of_re_pos hz))
  obtain ⟨hmaj, hle⟩ := hasSum_one_div_nat_add_sq_le hz hN
  refine (htail.norm_le_of_bounded hmaj fun n ↦ ?_).trans hle
  simpa only [Nat.cast_add] using norm_one_div_add_sq_le hz (n + N)

/-- The partial sums `D_N(z) = -γ + ∑_{n<N} (1/(n+1) - 1/(z+n))` of Gauss' series converge to
`ψ(z)` uniformly on `{z | 0 < re z ∧ ‖z - 1‖ ≤ C}`. -/
theorem tendstoUniformlyOn_sum_range_digamma (C : ℝ) :
    TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) ↦ -(Real.eulerMascheroniConstant : ℂ) +
        ∑ n ∈ range N, (1 / ((n : ℂ) + 1) - 1 / (z + n))) digamma atTop
      {z | 0 < z.re ∧ ‖z - 1‖ ≤ C} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hrate := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at hrate
  filter_upwards [hrate.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with N hε' hN z hz
  have hN' : (0 : ℝ) ≤ N := N.cast_nonneg
  rw [dist_eq_norm]
  calc _ ≤ ‖z - 1‖ / N := norm_digamma_sub_sum_range_le hz.1 hN
    _ ≤ C * (N : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hz.2 hN'
    _ < ε := hε'

/-- The partial sums `T_N(z) = ∑_{n<N} 1/(z+n)²` of Gauss' series for `ψ′` converge to `ψ′(z)`
uniformly on the half-plane `{z | a₀ ≤ re z}` for every `a₀ > 0`. -/
theorem tendstoUniformlyOn_sum_range_deriv_digamma {a₀ : ℝ} (ha₀ : 0 < a₀) :
    TendstoUniformlyOn (fun (N : ℕ) (z : ℂ) ↦ ∑ n ∈ range N, 1 / (z + n) ^ 2) (deriv digamma)
      atTop {z | a₀ ≤ z.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hrate : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) - 1 + a₀)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (a₀ - 1)
      tendsto_natCast_atTop_atTop)).congr fun N ↦ ?_
    simp only [Function.comp_apply, one_div]
    ring_nf
  filter_upwards [hrate.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with N hε' hN z hz
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [dist_eq_norm]
  refine ((norm_deriv_digamma_sub_sum_range_le (ha₀.trans_le hz) hN).trans ?_).trans_lt hε'
  gcongr

end Complex

namespace Real

/-- On `0 < σ ≤ 2`, `ψ(σ / 2) < log π`: the logarithmic derivative
`ψ(s / 2) / 2 - (log π) / 2` of `Γ_ℝ` is negative on `(0, 2]`. -/
theorem digamma_half_lt_log_pi {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) : digamma (σ / 2) < log π := by
  -- `ψ(σ / 2) ≤ ψ(1) = -γ < 0 < log π`.
  have hmono : digamma (σ / 2) ≤ digamma 1 :=
    monotoneOn_digamma (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr one_pos) (by linarith)
  have hγ : 0 < eulerMascheroniConstant := one_half_pos.trans one_half_lt_eulerMascheroniConstant
  have hπ : 0 < log π := log_pos (by linarith [pi_gt_three])
  linarith [digamma_one]

/-- On `0 < σ ≤ 2`, `ψ(σ) < log (2π)`: the logarithmic derivative `ψ(s) - log (2π)` of `Γ_ℂ` is
negative on `(0, 2]`. -/
theorem digamma_lt_log_two_mul_pi {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 2) :
    digamma σ < log (2 * π) := by
  -- `ψ(σ) ≤ ψ(2) = 1 - γ < 1 < log (2π)`, as `e < 3 < 2π`.
  have hmono : digamma σ ≤ digamma (1 + 1) :=
    monotoneOn_digamma (mem_Ioi.mpr hσ) (mem_Ioi.mpr (by norm_num)) (by linarith)
  have h2 : digamma (1 + 1) = 1 - eulerMascheroniConstant := by
    rw [digamma_apply_add_one (ne_neg_natCast_of_pos one_pos), digamma_one]
    ring
  have hγ : 0 < eulerMascheroniConstant := one_half_pos.trans one_half_lt_eulerMascheroniConstant
  have hlog : 1 < log (2 * π) := by
    rw [lt_log_iff_exp_lt (by positivity)]
    linarith [exp_one_lt_d9, pi_gt_three]
  linarith

end Real
