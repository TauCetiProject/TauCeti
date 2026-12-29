/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Sums of complex powers with exponents that are distinct modulo the integers

Let `h₁, …, hₙ` be holomorphic on a punctured neighbourhood of `0`, and let `ρ₁, …, ρₙ` be complex
exponents no two of which differ by an integer. If `∑ᵢ z^{ρᵢ} hᵢ(z) = 0` for the principal powers,
on the slit plane near `0`, then every `hᵢ` vanishes near `0`.

This is the independence statement for the local solutions `z^{ρᵢ} hᵢ(z)` of a linear differential
equation at a regular singular point with exponents that are distinct modulo `ℤ`. The `hᵢ` may have
a pole or an essential singularity at `0`.

In the coordinate `z = e^s` the sum becomes `∑ᵢ e^{ρᵢ s} hᵢ(e^s)`, holomorphic on a left half-plane,
where it vanishes identically. Replacing `s` by `s + 2πi m`, that is, continuing the sum `m` times
around `0`, multiplies the `i`-th term by `(e^{2πi ρᵢ})ᵐ`, and the numbers `e^{2πi ρᵢ}` are
distinct.

## Main results

* `Complex.eventually_eq_zero_of_sum_cpow_mul_eq_zero`: the independence statement.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

/-- If `∑ᵢ z^{ρᵢ} hᵢ(z)` vanishes on the slit disk of radius `r`, with every `hᵢ` holomorphic on the
punctured disk, then `∑ᵢ e^{ρᵢ s} hᵢ(e^s)` vanishes on the half-plane `Re s < log r`. -/
private theorem sum_exp_mul_comp_exp_eq_zero {ι : Type*} {s : Finset ι} {ρ : ι → ℂ}
    {h : ι → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : ∀ i ∈ s, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → AnalyticAt ℂ (h i) z)
    (h0 : ∀ z ∈ slitPlane, ‖z‖ < r → ∑ i ∈ s, z ^ ρ i * h i z = 0) {w : ℂ}
    (hw : w.re < Real.log r) : ∑ i ∈ s, exp (ρ i * w) * h i (exp w) = 0 := by
  have hnorm {u : ℂ} (hu : u.re < Real.log r) : ‖exp u‖ < r := by
    rw [norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).1 hu
  have hA : AnalyticOnNhd ℂ (fun u => ∑ i ∈ s, exp (ρ i * u) * h i (exp u))
      {u | u.re < Real.log r} := fun u hu =>
    Finset.analyticAt_fun_sum _ fun i hi =>
      (analyticAt_const.mul analyticAt_id).cexp.mul
        ((hh i hi _ (exp_ne_zero u) (hnorm hu)).comp analyticAt_cexp)
  -- The sum vanishes near the real point `log r - 1`, where `log (e^u) = u`.
  have hx : (((Real.log r - 1 : ℝ) : ℂ)).re < Real.log r := by simp
  refine hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_lt _).isPreconnected hx ?_ hw
  have him : ∀ᶠ u : ℂ in 𝓝 ((Real.log r - 1 : ℝ) : ℂ), |u.im| < π :=
    (continuous_abs.comp continuous_im).continuousAt.eventually_lt continuousAt_const
      (by simpa using Real.pi_pos)
  filter_upwards [him, (isOpen_re_lt (Real.log r)).mem_nhds hx] with u hu hur
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
  have hlog : log (exp u) = u := log_exp hu₁ hu₂.le
  have hslit : exp u ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg, ← log_im, hlog]
    exact ⟨hu₂.ne, exp_ne_zero u⟩
  rw [Pi.zero_apply, ← h0 _ hslit (hnorm hur)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cpow_def_of_ne_zero (exp_ne_zero u), hlog, mul_comm (ρ i)]

/-- **Independence of powers with exponents distinct modulo `ℤ`.** Let `hᵢ`, `i ∈ s`, be holomorphic
on a punctured neighbourhood of `0`, and let no two of the exponents `ρᵢ` differ by an integer. If
`∑ᵢ z^{ρᵢ} hᵢ(z) = 0`, with principal powers, for all `z` in the slit plane near `0`, then each `hᵢ`
vanishes on a punctured neighbourhood of `0`. -/
theorem eventually_eq_zero_of_sum_cpow_mul_eq_zero {ι : Type*} {s : Finset ι} {ρ : ι → ℂ}
    {h : ι → ℂ → ℂ} (hρ : (s : Set ι).Pairwise fun i j => ∀ k : ℤ, ρ i - ρ j ≠ k)
    (hh : ∀ i ∈ s, ∀ᶠ z in 𝓝[≠] 0, AnalyticAt ℂ (h i) z)
    (h0 : ∀ᶠ z in 𝓝[slitPlane] 0, ∑ i ∈ s, z ^ ρ i * h i z = 0) {i : ι} (hi : i ∈ s) :
    ∀ᶠ z in 𝓝[≠] 0, h i z = 0 := by
  have hh' := (Finset.eventually_all s).2 hh
  rw [eventually_nhdsWithin_iff] at hh' h0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hh'.and h0)
  simp only [dist_zero_right] at hball
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨r, hr, fun z hz hz0 => ?_⟩)
  rw [dist_zero_right] at hz
  have hz0 : z ≠ 0 := hz0
  have hre : (log z).re < Real.log r := by
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.2 hz0) hz
  -- Continue the sum `m` times around `0`.
  have hsum (m : ℕ) (_ : m ≥ 0) :
      ∑ j ∈ s, (exp (ρ j * log z) * h j z) * exp (2 * π * I * ρ j) ^ m = 0 := by
    have hm := sum_exp_mul_comp_exp_eq_zero hr
      (fun j hj u hu hur => (hball hur).1 hu j hj) (fun u hu hur => (hball hur).2 hu)
      (w := log z + m * (2 * π * I)) (by simpa using hre)
    rw [← hm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exp_add, exp_nat_mul_two_pi_mul_I, mul_one, exp_log hz0, ← exp_natCast_mul, mul_right_comm,
      ← exp_add]
    ring_nf
  have hinj : InjOn (fun j => exp (2 * π * I * ρ j)) (s : Set ι) := by
    intro j hj k hk hjk
    by_contra hne
    obtain ⟨m, hm⟩ := exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff.1 hjk
    exact hρ hj hk hne m (by rw [hm]; ring)
  exact (mul_eq_zero.1 (TauCeti.eq_zero_of_forall_ge_sum_mul_pow_eq_zero hinj hsum hi
    (exp_ne_zero _))).resolve_left (exp_ne_zero _)

end Complex
