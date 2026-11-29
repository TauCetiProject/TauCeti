/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.MellinTransform.ExpKernel
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The Hurwitz series with a complex parameter

For complex `s` and `c` the Hurwitz series is
`ζ_H(s, c) = ∑_{n ≥ 0} exp (-s log (n + c))`,
with Mathlib's principal logarithm. On `1 < re s` this logarithmic series converges absolutely in
the formal sense for every `c : ℂ` (using Lean's totalized `Complex.log 0 = 0`, so at an
exceptional shift `c = -n` (`n : ℕ`) the `n`-th summand `exp (-s * log 0)` equals `1`). The
principal-power series `∑_{n ≥ 0} (n + c) ^ (-s)` also converges absolutely on `1 < re s` for every
`c : ℂ`, with exceptional `n`-th summand `0 ^ (-s) = 0` at `c = -n`. Consequently the two series
agree whenever `c` is not a nonpositive integer (`∀ n : ℕ, c ≠ -n`), whereas at `c = -n` they
converge to sums differing by `1`.
Mathlib's `hurwitzZeta` only takes a parameter on the circle `ℝ / ℤ`; on the right half-plane
`0 < re c` the complex parameter is the one in which the Hurwitz function is continued jointly
in `(s, c)`, and the Gamma integral below is the starting point of that continuation.

## Main definitions

* `TauCeti.complexHurwitzSeries s c`: the Hurwitz series `∑_{n ≥ 0} exp (-s log (n + c))`.

## Main results

* `TauCeti.summable_norm_complexHurwitzSeries`, `TauCeti.hasSum_complexHurwitzSeries`: absolute
  convergence on `1 < re s`, for every `c : ℂ`, with principal-power forms
  `TauCeti.hasSum_complexHurwitzSeries_cpow` (`∀ n, c ≠ -n`) and
  `TauCeti.hasSum_complexHurwitzSeries_cpow_of_re_pos` (`0 < re c`).
* `TauCeti.complexHurwitzSeries_eq_tsum_cpow`: the terms are principal powers `(n + c) ^ (-s)`
  when `c` is not a nonpositive integer; `TauCeti.complexHurwitzSeries_eq_tsum_cpow_of_re_pos`
  specializes this to `0 < re c`.
* `TauCeti.complexHurwitzSeries_add_natCast`, `TauCeti.complexHurwitzSeries_add_one`: on
  `1 < re s`, the shift `ζ_H(s, c + 1) = ζ_H(s, c) - exp (-s log c)` and its iterates, with
  principal-power forms `TauCeti.complexHurwitzSeries_add_natCast_cpow`,
  `TauCeti.complexHurwitzSeries_add_natCast_cpow_of_re_pos`, and
  `TauCeti.complexHurwitzSeries_add_one_cpow`.
* `TauCeti.complexHurwitzSeries_ofReal`: on `1 < re s` and for real `0 < a ≤ 1`, the series is
  Mathlib's `hurwitzZeta a s`, read at the representative `a` of its class in `ℝ / ℤ`.
* `TauCeti.complexHurwitzSeries_one`, `TauCeti.complexHurwitzSeries_one_half`: on `1 < re s`,
  `ζ_H(s, 1) = ζ(s)` and `ζ_H(s, 1 / 2) = (2 ^ s - 1) ζ(s)`.
* `TauCeti.complexHurwitzSeries_eq_integral`: the Gamma integral
  `ζ_H(s, c) = Γ(s)⁻¹ ∫₀^∞ t ^ (s - 1) e^{-ct} / (1 - e^{-t}) dt` for `1 < re s` and `0 < re c`.

## References

* A. Hurwitz, *Einige Eigenschaften der Dirichlet'schen Functionen
  `F(s) = ∑ (D/n) ⋅ 1/n^s`, die bei der Bestimmung der Classenanzahlen binärer quadratischer
  Formen auftreten*, Z. Math. Phys. **27** (1882), 86–101.
* [NIST DLMF, §25.11](https://dlmf.nist.gov/25.11), equations (25.11.1), (25.11.3) and
  (25.11.25).
-/

public section

open Complex Set MeasureTheory Filter

namespace TauCeti

/-- The Hurwitz series `ζ_H(s, c) = ∑_{n ≥ 0} exp (-s log (n + c))` with a complex parameter `c`,
using Mathlib's principal logarithm. On `1 < re s` it converges absolutely in the formal sense for
every `c : ℂ` (`TauCeti.hasSum_complexHurwitzSeries`); outside that half-plane the sum carries no
meaning. It equals the principal-power series `∑' n : ℕ, ((n : ℂ) + c) ^ (-s)` whenever
`∀ n : ℕ, c ≠ -n` (`TauCeti.complexHurwitzSeries_eq_tsum_cpow`), whereas at `c = -n` (`n : ℕ`) the
`n`-th summand of the logarithmic series is `exp (-s * log 0) = 1` (by `Complex.log_zero`) while
the principal-power summand is `0 ^ (-s) = 0` (by `Complex.zero_cpow` on `1 < re s`), so the two
series converge to sums differing by `1`. -/
noncomputable def complexHurwitzSeries (s c : ℂ) : ℂ :=
  ∑' n : ℕ, exp (-s * log (n + c))

/-- The defining series of `TauCeti.complexHurwitzSeries`. -/
theorem complexHurwitzSeries_def (s c : ℂ) :
    complexHurwitzSeries s c = ∑' n : ℕ, exp (-s * log (n + c)) :=
  (rfl)

/-- On `1 < re s` the Hurwitz series converges absolutely, for every complex parameter `c`. -/
theorem summable_norm_complexHurwitzSeries (c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖exp (-s * log (n + c))‖ := by
  refine (summable_norm_natCast_add_cpow_neg hs c).congr_cofinite ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [c.eventually_re_natCast_add_pos] with n hn
  have hne : (n : ℂ) + c ≠ 0 := Complex.ne_zero_of_re_pos hn
  rw [cpow_def_of_ne_zero hne, mul_comm]

/-- On `1 < re s` the Hurwitz series converges, for every complex parameter `c`. -/
theorem summable_complexHurwitzSeries (c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ exp (-s * log (n + c)) :=
  (summable_norm_complexHurwitzSeries c hs).of_norm

/-- On `1 < re s` the Hurwitz series has sum `TauCeti.complexHurwitzSeries s c`. -/
theorem hasSum_complexHurwitzSeries (c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ exp (-s * log (n + c))) (complexHurwitzSeries s c) :=
  (summable_complexHurwitzSeries c hs).hasSum

/-- When `c` is not a nonpositive integer, the terms of the Hurwitz series are the principal
powers `(n + c) ^ (-s)`. -/
theorem complexHurwitzSeries_eq_tsum_cpow (s : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -n) :
    complexHurwitzSeries s c = ∑' n : ℕ, ((n : ℂ) + c) ^ (-s) := by
  refine tsum_congr fun n ↦ ?_
  have hw : (n : ℂ) + c ≠ 0 := by
    rw [add_comm, ← sub_neg_eq_add]
    exact sub_ne_zero.mpr (hc n)
  rw [cpow_def_of_ne_zero hw, mul_comm]

/-- On the right half-plane `0 < re c` the terms of the Hurwitz series are the principal powers
`(n + c) ^ (-s)`. -/
theorem complexHurwitzSeries_eq_tsum_cpow_of_re_pos (s : ℂ) {c : ℂ} (hc : 0 < c.re) :
    complexHurwitzSeries s c = ∑' n : ℕ, ((n : ℂ) + c) ^ (-s) :=
  complexHurwitzSeries_eq_tsum_cpow s (Complex.ne_neg_natCast_of_re_pos hc)

/-- On `1 < re s` and for `c` not a nonpositive integer, the principal-power series
`n ↦ (n + c) ^ (-s)` has sum `TauCeti.complexHurwitzSeries s c`. -/
theorem hasSum_complexHurwitzSeries_cpow {s c : ℂ} (hs : 1 < s.re) (hc : ∀ n : ℕ, c ≠ -n) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + c) ^ (-s)) (complexHurwitzSeries s c) := by
  rw [complexHurwitzSeries_eq_tsum_cpow s hc]
  exact (summable_natCast_add_cpow_neg hs c).hasSum

/-- On `1 < re s` and `0 < re c`, the principal-power series `n ↦ (n + c) ^ (-s)` has sum
`TauCeti.complexHurwitzSeries s c`. -/
theorem hasSum_complexHurwitzSeries_cpow_of_re_pos {s c : ℂ} (hs : 1 < s.re) (hc : 0 < c.re) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + c) ^ (-s)) (complexHurwitzSeries s c) :=
  hasSum_complexHurwitzSeries_cpow hs (Complex.ne_neg_natCast_of_re_pos hc)

/-- On `1 < re s`, shifting the parameter by `k : ℕ` removes the first `k` terms of the Hurwitz
series. -/
theorem complexHurwitzSeries_add_natCast (c : ℂ) {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    complexHurwitzSeries s (c + k) =
      complexHurwitzSeries s c - ∑ j ∈ Finset.range k, exp (-s * log (j + c)) := by
  rw [complexHurwitzSeries, complexHurwitzSeries,
    ← (summable_complexHurwitzSeries c hs).sum_add_tsum_nat_add k, add_sub_cancel_left]
  refine tsum_congr fun n ↦ ?_
  congr 3
  push_cast
  ring

/-- On `1 < re s`, principal-power form of the `c ↦ c + k` shift relation when `c ≠ -j` for all
`j < k`. -/
theorem complexHurwitzSeries_add_natCast_cpow {s c : ℂ} (hs : 1 < s.re) (k : ℕ)
    (hc : ∀ j : ℕ, j < k → c ≠ -j) :
    complexHurwitzSeries s (c + k) =
      complexHurwitzSeries s c - ∑ j ∈ Finset.range k, ((j : ℂ) + c) ^ (-s) := by
  rw [complexHurwitzSeries_add_natCast c hs k]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hw : (j : ℂ) + c ≠ 0 := by
    rw [add_comm, ← sub_neg_eq_add]
    exact sub_ne_zero.mpr (hc j (Finset.mem_range.mp hj))
  rw [cpow_def_of_ne_zero hw, mul_comm]

/-- On `0 < re c` and `1 < re s`, shifting the parameter by `k : ℕ` removes the first `k`
principal-power terms of the Hurwitz series. -/
theorem complexHurwitzSeries_add_natCast_cpow_of_re_pos {s c : ℂ} (hs : 1 < s.re)
    (hc : 0 < c.re) (k : ℕ) :
    complexHurwitzSeries s (c + k) =
      complexHurwitzSeries s c - ∑ j ∈ Finset.range k, ((j : ℂ) + c) ^ (-s) :=
  complexHurwitzSeries_add_natCast_cpow hs k fun j _ ↦ Complex.ne_neg_natCast_of_re_pos hc j

/-- On `1 < re s`, the shift relation `ζ_H(s, c + 1) = ζ_H(s, c) - exp (-s log c)` of the
Hurwitz series. -/
theorem complexHurwitzSeries_add_one (c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    complexHurwitzSeries s (c + 1) = complexHurwitzSeries s c - exp (-s * log c) := by
  simpa using complexHurwitzSeries_add_natCast c hs 1

/-- Principal-power form of the one-step shift relation `ζ_H(s, c + 1) = ζ_H(s, c) - c ^ (-s)`
for `c ≠ 0` and `1 < re s`. -/
theorem complexHurwitzSeries_add_one_cpow {s c : ℂ} (hs : 1 < s.re) (hc : c ≠ 0) :
    complexHurwitzSeries s (c + 1) = complexHurwitzSeries s c - c ^ (-s) := by
  simpa using complexHurwitzSeries_add_natCast_cpow hs 1 fun j hj ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    simpa using hc

/-- For real `0 < a ≤ 1` and `1 < re s`, the Hurwitz series is Mathlib's Hurwitz zeta function at
the class of `a` in `ℝ / ℤ`, whose representative in `(0, 1]` is `a` itself. -/
theorem complexHurwitzSeries_ofReal {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    complexHurwitzSeries s a = HurwitzZeta.hurwitzZeta a s := by
  rw [← (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨ha.le, ha'⟩ hs).tsum_eq,
    complexHurwitzSeries_eq_tsum_cpow_of_re_pos s (by simpa using ha)]
  simp_rw [one_div, cpow_neg]

/-- At `c = 1` and `1 < re s`, the Hurwitz series is the Riemann zeta function. -/
theorem complexHurwitzSeries_one {s : ℂ} (hs : 1 < s.re) :
    complexHurwitzSeries s 1 = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs,
    complexHurwitzSeries_eq_tsum_cpow_of_re_pos s (by norm_num)]
  simp_rw [one_div, cpow_neg]

/-- At `c = 1 / 2` and `1 < re s`, the Hurwitz series is `(2 ^ s - 1) ζ(s)`: the odd terms of
`ζ(s)` contribute `(1 - 2 ^ (-s)) ζ(s)`, and `(n + 1 / 2) ^ (-s) = 2 ^ s (2 n + 1) ^ (-s)`. -/
theorem complexHurwitzSeries_one_half {s : ℂ} (hs : 1 < s.re) :
    complexHurwitzSeries s (1 / 2) = (2 ^ s - 1) * riemannZeta s := by
  have h2 : (2 : ℂ) ^ s ≠ 0 := by simp
  rw [complexHurwitzSeries_eq_tsum_cpow_of_re_pos s (c := 1 / 2) (by norm_num)]
  calc ∑' n : ℕ, ((n : ℂ) + 1 / 2) ^ (-s)
        = ∑' k : ℕ, 2 ^ s * (2 * (k : ℂ) + 1) ^ (-s) := by
          refine tsum_congr fun k ↦ ?_
          have : (k : ℂ) + 1 / 2 = ((2 * k + 1 : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, ofReal_mul_cpow (by positivity),
            mul_comm (((2 * k + 1 : ℝ) : ℂ) ^ (-s))]
          push_cast
          have harg : arg 2 ≠ Real.pi := by
            rw [← ofReal_ofNat, arg_ofReal_of_nonneg zero_le_two]; exact Real.pi_pos.ne
          rw [inv_cpow _ _ harg, cpow_neg, inv_inv]
      _ = (2 ^ s - 1) * riemannZeta s := by
          rw [tsum_mul_left, (hasSum_two_mul_add_one_cpow_neg_riemannZeta hs).tsum_eq, cpow_neg]
          field_simp

/-- The Gamma integral of the Hurwitz series: for `1 < re s` and `0 < re c`,
`ζ_H(s, c) = Γ(s)⁻¹ ∫₀^∞ t ^ (s - 1) e^{-ct} / (1 - e^{-t}) dt`. -/
theorem complexHurwitzSeries_eq_integral {s c : ℂ} (hs : 1 < s.re) (hc : 0 < c.re) :
    complexHurwitzSeries s c = (Gamma s)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t))) := by
  have hs0 : 0 < s.re := by linarith
  have hsum := hasSum_integral_Ioi_zero_cpow_mul_exp_neg_mul hs hc
  have hterm (k : ℕ) :
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(((k : ℂ) + c) * t))) =
        Gamma s * ((k : ℂ) + c) ^ (-s) :=
    integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs0 (Complex.natCast_add_re_pos k hc)
  simp_rw [hterm] at hsum
  have hΓ : Gamma s * complexHurwitzSeries s c = ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t))) := by
    rw [← (hasSum_complexHurwitzSeries_cpow_of_re_pos hs hc).tsum_eq, ← tsum_mul_left,
      hsum.tsum_eq]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← neg_mul, Complex.exp_neg_mul_div_one_sub_exp_neg]
  rw [← hΓ, inv_mul_cancel_left₀ (Gamma_ne_zero_of_re_pos hs0)]

end TauCeti
