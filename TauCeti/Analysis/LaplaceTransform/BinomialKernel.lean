/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Analytic.Binomial

/-!
# Laplace integrals of a binomial kernel

For `Re a > 0` and complex `c`, the integral

`F(w) = ∫₀^∞ e^{-t} t^{a - 1} (1 + w t)^c dt`

converges for `w` in every closed sector `|arg w| ≤ π - δ`, `δ > 0`. With `w = 1/z` it is
`Γ(a) z^a U(a, a + c + 1, z)`, the integral form of Tricomi's function (DLMF 13.4.4), and with
`c = a - 1` and `w = 1/(2z)` it is the integral factor of `K_{a - 1/2}(z)` and of the Hankel
functions. Expanding the kernel by the binomial series and integrating termwise gives an asymptotic
expansion as `w → 0`,

`F(w) = ∑_{k < N} (c choose k) Γ(a + k) w^k + O(|w|^N)`,

uniformly in the sector. Watson's lemma would give this only in sectors `|arg w| ≤ π / 2 - δ`; here
the kernel has polynomial growth in the larger sector, because `1 + w t` stays away from `0` there.
The series itself diverges for `w ≠ 0` unless `c` is a natural number.

The binomial series of `(1 + u)^c` converges only for `|u| < 1`, so the termwise integration rests
on a bound of its remainder for all `u` in the sector, `O(|u|^N (1 + |u|)^{max 0 (Re c)})`
(`Complex.exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le`).

## Main results

* `Complex.integrableOn_exp_neg_mul_cpow_mul_one_add_mul_cpow`: convergence of the integral.
* `Complex.isBigO_integral_exp_neg_mul_cpow_mul_one_add_mul_cpow_sub_sum`: its expansion as
  `w → 0` in the sector.

## References

* *NIST Digital Library of Mathematical Functions*, 13.4.4 and 13.7.3, <https://dlmf.nist.gov/13>.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Complex

/-- The dominating function `e^{-t} t^{s - 1} (1 + t)^m` is integrable on `(0, ∞)` for `s > 0`
and `m ≥ 0`. -/
private theorem integrableOn_exp_neg_mul_rpow_mul_one_add_rpow {s m : ℝ} (hs : 0 < s)
    (hm : 0 ≤ m) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (s - 1) * (1 + t) ^ m) (Ioi 0) := by
  have h := ((Real.GammaIntegral_convergent hs).add
    (Real.GammaIntegral_convergent (add_pos_of_pos_of_nonneg hs hm))).const_mul (2 ^ m)
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hle : (1 + t) ^ m ≤ 2 ^ m * (1 + t ^ m) := by
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have htm := Real.rpow_nonneg ht.le m
    rcases le_total t 1 with ht1 | ht1
    · have : (1 + t) ^ m ≤ 2 ^ m := Real.rpow_le_rpow (by positivity) (by linarith) hm
      nlinarith
    · have : (1 + t) ^ m ≤ (2 * t) ^ m := Real.rpow_le_rpow (by positivity) (by linarith) hm
      rw [Real.mul_rpow zero_le_two ht.le] at this
      nlinarith
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, add_sub_right_comm,
    Real.rpow_add ht]
  calc Real.exp (-t) * t ^ (s - 1) * (1 + t) ^ m
      ≤ Real.exp (-t) * t ^ (s - 1) * (2 ^ m * (1 + t ^ m)) := by gcongr
    _ = _ := by ring

/-- On the sector `|arg w| ≤ π - δ` and for `|w| ≤ 1`, the integrand of the remainder is at most
`C |w|^N` times the dominating function. -/
private theorem norm_exp_neg_mul_cpow_mul_remainder_le {a c w : ℂ} {N : ℕ} {C δ t : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ u : ℂ, |arg u| ≤ π - δ →
      ‖(1 + u) ^ c - ∑ k ∈ Finset.range N, Ring.choose c k * u ^ k‖ ≤
        C * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re))
    (hw : |arg w| ≤ π - δ) {R : ℝ} (hR : 1 ≤ R) (hwR : ‖w‖ ≤ R) (ht : 0 < t) :
    ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) *
        ((1 + w * t) ^ c - ∑ k ∈ Finset.range N, Ring.choose c k * (w * t) ^ k)‖ ≤
      C * R ^ max 0 c.re * ‖w‖ ^ N *
        (Real.exp (-t) * t ^ (a.re + N - 1) * (1 + t) ^ max 0 c.re) := by
  have hnorm : ‖w * t‖ = ‖w‖ * t := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
  have h := hbound (w * t) (by rwa [arg_mul_ofReal w ht])
  rw [hnorm] at h
  have hone : 1 + ‖w‖ * t ≤ R * (1 + t) := by nlinarith
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
    show a.re + N - 1 = a.re - 1 + N by ring, Real.rpow_add_natCast ht.ne']
  calc Real.exp (-t) * t ^ (a.re - 1) * _
      ≤ Real.exp (-t) * t ^ (a.re - 1) *
          (C * ((‖w‖ * t) ^ N * (R * (1 + t)) ^ max 0 c.re)) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
        gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_pow]
        ring

/-- **Convergence of the Laplace integral of a binomial kernel.** For `Re a > 0` and `w` off the
negative real axis, `t ↦ e^{-t} t^{a - 1} (1 + w t)^c` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_cpow_mul_one_add_mul_cpow {a : ℂ} (ha : 0 < a.re) (c : ℂ)
    {w : ℂ} (hw : arg w ≠ π) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * (1 + w * t) ^ c)
      (Ioi 0) := by
  have harg : |arg w| < π := abs_lt.2 ⟨neg_pi_lt_arg w, (arg_le_pi w).lt_of_ne hw⟩
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le c 0 (sub_pos.2 harg)
  refine ((integrableOn_exp_neg_mul_rpow_mul_one_add_rpow ha (le_max_left 0 c.re)).const_mul
    (C * (1 + ‖w‖) ^ max 0 c.re)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simpa using norm_exp_neg_mul_cpow_mul_remainder_le (a := a) hC hbound (by simp)
    (by simp : 1 ≤ 1 + ‖w‖) (by simp) ht

/-- The `k`-th term of the expansion:
`∫₀^∞ e^{-t} t^{a - 1} b (w t)^k dt = b Γ(a + k) w^k`, with its convergence. -/
private theorem integral_exp_neg_mul_cpow_mul_pow {a : ℂ} (ha : 0 < a.re) (b w : ℂ) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * (b * (w * t) ^ k))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * (b * (w * t) ^ k) =
        b * Gamma (a + k) * w ^ k := by
  have hak : 0 < (a + k).re := by
    rw [add_re, natCast_re]
    positivity
  have heq : EqOn (fun t : ℝ ↦ b * w ^ k * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (a + k - 1)))
      (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * (b * (w * t) ^ k)) (Ioi 0) := by
    intro t (ht : 0 < t)
    simp only
    rw [add_sub_right_comm, cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), cpow_natCast, mul_pow]
    ring
  refine ⟨IntegrableOn.congr_fun ((GammaIntegral_convergent hak).const_mul (b * w ^ k)) heq
    measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, Gamma_eq_integral hak,
    GammaIntegral]
  ring

/-- **The Laplace integral of a binomial kernel near `w = 0`.** For `Re a > 0` and `δ > 0`,
`∫₀^∞ e^{-t} t^{a - 1} (1 + w t)^c dt = ∑_{k < N} (c choose k) Γ(a + k) w^k + O(|w|^N)` as
`w → 0` in the sector `|arg w| ≤ π - δ`. -/
theorem isBigO_integral_exp_neg_mul_cpow_mul_one_add_mul_cpow_sub_sum {a : ℂ} (ha : 0 < a.re)
    (c : ℂ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun w : ℂ ↦ (∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * (1 + w * t) ^ c) -
      ∑ k ∈ Finset.range N, Ring.choose c k * Gamma (a + k) * w ^ k)
      =O[𝓝 0 ⊓ 𝓟 {w | |arg w| ≤ π - δ}] fun w ↦ w ^ N := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le c N hδ
  have hG := integrableOn_exp_neg_mul_rpow_mul_one_add_rpow
    (add_pos_of_pos_of_nonneg ha N.cast_nonneg) (le_max_left 0 c.re)
  refine Asymptotics.IsBigO.of_bound (C * ∫ t in Ioi (0 : ℝ),
    Real.exp (-t) * t ^ (a.re + N - 1) * (1 + t) ^ max 0 c.re) ?_
  filter_upwards [mem_inf_of_left (Metric.closedBall_mem_nhds (0 : ℂ) one_pos),
    mem_inf_of_right (mem_principal_self _)] with w hw1 (hw : |arg w| ≤ π - δ)
  have hwπ : arg w ≠ π := fun h ↦ by
    rw [h, abs_of_pos Real.pi_pos] at hw
    linarith
  have hterm (k : ℕ) := integral_exp_neg_mul_cpow_mul_pow ha (Ring.choose c k) w k
  rw [← Finset.sum_congr rfl fun k _ ↦ (hterm k).2,
    ← integral_finsetSum _ fun k _ ↦ (hterm k).1,
    ← integral_sub (integrableOn_exp_neg_mul_cpow_mul_one_add_mul_cpow ha c hwπ)
      (integrable_finsetSum _ fun k _ ↦ (hterm k).1), norm_pow]
  calc _ ≤ ∫ t in Ioi (0 : ℝ), C * ‖w‖ ^ N *
        (Real.exp (-t) * t ^ (a.re + N - 1) * (1 + t) ^ max 0 c.re) := by
        refine norm_integral_le_of_norm_le (hG.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [← Finset.mul_sum, ← mul_sub]
        simpa using norm_exp_neg_mul_cpow_mul_remainder_le (a := a) hC hbound hw le_rfl
          (by simpa using hw1) ht
    _ = _ := by rw [integral_const_mul]; ring

end Complex
