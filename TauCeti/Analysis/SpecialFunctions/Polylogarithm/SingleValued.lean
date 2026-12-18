/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BernoulliCoeff
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BlochWigner
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Boundary
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Conj

/-!
# Zagier's single-valued polylogarithms

For a weight `n ≥ 2`, Zagier's real single-valued polylogarithm is

`Lₙ(z) = πₙ (∑_{k < n} cₖ Li_{n - k}(z) log^k |z|)`,

where `cₖ = 2^k Bₖ / k!` are the Bernoulli coefficients `TauCeti.Polylog.bernoulliCoeff` (with
`B₁ = -1 / 2`), `Liⱼ` is the principal polylogarithm `TauCeti.Polylog.polylog` (with its lower
boundary values on the cut `(1, ∞)`), and the parity projection `πₙ` is the real part for odd `n`
and the imaginary part for even `n`. Although each `Liⱼ` is many-valued, Zagier showed that this
combination does not depend on the branch chosen, so that `Lₙ` is real analytic on `ℂ ∖ {0, 1}`,
across the cut, and continuous on the Riemann sphere; these analytic properties are not proved in
this file. The family supplies the real regulators of odd and even weight; in weight two it is the
Bloch–Wigner dilogarithm.

This file defines `Lₙ` (`TauCeti.Polylog.singleValued`) by the displayed finite sum at every point
of `ℂ`, and its extension `TauCeti.Polylog.singleValuedSphere` to the Riemann sphere
`OnePoint ℂ` by the value `0` at `∞`. No case distinction is needed at `0` and `1`: every `Liⱼ`
vanishes at `0`, and at `1` the logarithm `log |1|` vanishes, so the sum reduces to
`Liₙ(1) = ζ(n)`, whose imaginary part is zero. For `n ≥ 2` the endpoint values `Lₙ(0) = 0` and
`Lₙ(1) = ζ(n)` (odd `n`) or `0` (even `n`) are therefore theorems rather than conventions; they are
the values of the classical continuous extension of `Lₙ`.

On the unit circle `log |z| = 0`, so `Lₙ(z) = πₙ(Liₙ(z))`: the parity projection of Mathlib's
exponential zeta function, with Fourier series `∑ cos (k t) / k^n` in odd weight and
`∑ sin (k t) / k^n` in even weight at `z = e^{it}`. In weight two, `c₀ = 1` and `c₁ = -1` give
`L₂(z) = Im (Li₂(z) - Li₁(z) log |z|)`, which is the Bloch–Wigner function
`TauCeti.Polylog.blochWigner`. Even weights vanish on the real axis: on `(-∞, 1]` every `Liⱼ` is
real, and on the cut `(1, ∞)` the imaginary parts combine into a vanishing odd Bernoulli transform;
from the closed-disc values `Liₙ(-1) = (2^{1 - n} - 1) ζ(n)`, odd weights do not vanish
identically on the real axis: `L₃(-1) = -3 ζ(3) / 4`.

The definition is meant for `n ≥ 2`. In weight one the truncated sum is `-log |1 - z|`, which is
neither `log |z|` nor Zagier's `P₁(z) = log |z| / 2 - log |1 - z|`, whose extra term `k = n` (with
the auxiliary convention `Li₀ = -1/2`) has vanishing projection in every weight `n ≥ 2`; in weight
zero the sum is empty.

## Main definitions

* `TauCeti.Polylog.singleValued`: Zagier's single-valued polylogarithm `Lₙ : ℂ → ℝ`.
* `TauCeti.Polylog.singleValuedSphere`: its extension to `OnePoint ℂ` by `Lₙ(∞) = 0`.

## Main results

* `TauCeti.Polylog.singleValued_zero`: `Lₙ(0) = 0`.
* `TauCeti.Polylog.singleValued_one_of_odd`, `TauCeti.Polylog.singleValued_one_of_even`:
  `Lₙ(1) = ζ(n)` for odd `n ≥ 2`, and `Lₙ(1) = 0` for even `n`, a case of
  `TauCeti.Polylog.singleValued_ofReal_of_even`: `Lₙ(x) = 0` for even `n` and every real `x`;
  `TauCeti.Polylog.singleValued_one_pos_of_odd` and `TauCeti.Polylog.singleValued_three_one`
  record `L₃(1) = ζ(3) > 0`.
* `TauCeti.Polylog.singleValued_of_norm_eq_one`: on the unit circle, `Lₙ(z) = πₙ(Liₙ(z))`.
* `TauCeti.Polylog.singleValued_exp_two_pi_mul_I`: `Lₙ(e^{2πia}) = πₙ(expZeta a n)`.
* `TauCeti.Polylog.hasSum_singleValued_exp_mul_I_of_odd`,
  `TauCeti.Polylog.hasSum_singleValued_exp_mul_I_of_even`: the Fourier series of `Lₙ` on the unit
  circle.
* `TauCeti.Polylog.singleValued_neg_one_of_odd`, `TauCeti.Polylog.singleValued_three_neg_one`:
  `Lₙ(-1) = (2^{1 - n} - 1) ζ(n)` for odd `n ≥ 2`, so `L₃(-1) = -3 ζ(3) / 4`.
* `TauCeti.Polylog.singleValued_two_eq_blochWigner`: `L₂ = D`.

## References

* Don Zagier, *Polylogarithms, Dedekind zeta functions and the algebraic K-theory of fields*,
  in *Arithmetic Algebraic Geometry* (Texel, 1989), Progress in Mathematics 89,
  Birkhäuser (1991), pp. 391–430, §7, (33), p. 413, and p. 414.
* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §3.1, (18)–(19), p. 57, and §3.2, (23)–(24), p. 58.
* Alexander B. Goncharov and Daniil Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, arXiv:1803.08585, §1.1, (1), p. 3.
-/

public section

open Finset Real
open scoped OnePoint

namespace TauCeti.Polylog

/-- **Zagier's single-valued polylogarithm** `Lₙ(z)`: the real part (odd `n`) or the imaginary
part (even `n`) of `∑_{k < n} cₖ Li_{n - k}(z) log^k |z|`, with the Bernoulli coefficients
`cₖ = bernoulliCoeff k` and the principal polylogarithms. It takes the values `Lₙ(0) = 0`
(`singleValued_zero`) and `Lₙ(1) = ζ(n)` for odd `n ≥ 2` or `0` for even `n`
(`singleValued_one_of_odd`, `singleValued_one_of_even`), and in weight two it is the Bloch–Wigner
function (`singleValued_two_eq_blochWigner`). It is meant for `n ≥ 2`. -/
noncomputable def singleValued (n : ℕ) (z : ℂ) : ℝ :=
  let w : ℂ := ∑ k ∈ range n,
    (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k
  if Odd n then w.re else w.im

/-- The defining finite Bernoulli sum of `singleValued`, at every point of `ℂ`. -/
theorem singleValued_def (n : ℕ) (z : ℂ) :
    singleValued n z =
      let w : ℂ := ∑ k ∈ range n,
        (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k
      if Odd n then w.re else w.im :=
  (rfl)

/-- In odd weight, `Lₙ(z)` is the real part of the Bernoulli sum. -/
theorem singleValued_of_odd {n : ℕ} (hodd : Odd n) (z : ℂ) :
    singleValued n z = (∑ k ∈ range n,
      (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k).re := by
  simp [singleValued_def, hodd]

/-- In even weight, `Lₙ(z)` is the imaginary part of the Bernoulli sum. -/
theorem singleValued_of_even {n : ℕ} (heven : Even n) (z : ℂ) :
    singleValued n z = (∑ k ∈ range n,
      (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k).im := by
  simp [singleValued_def, Nat.not_odd_iff_even.mpr heven]

/-- `Lₙ(0) = 0` in every weight. -/
@[simp]
theorem singleValued_zero (n : ℕ) : singleValued n 0 = 0 := by
  simp [singleValued_def]

/-- On the unit circle the logarithmic corrections vanish: for `n ≥ 1` and `‖z‖ = 1`,
`Lₙ(z)` is the real part (odd `n`) or imaginary part (even `n`) of `Liₙ(z)`. This includes
the point `z = 1`. -/
theorem singleValued_of_norm_eq_one {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    singleValued n z = if Odd n then (polylog n z).re else (polylog n z).im := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [singleValued_def, hz, Finset.sum_range_succ']

/-- For odd `n ≥ 2`, the value of `Lₙ` at `1` is the zeta value `ζ(n)`. -/
theorem singleValued_one_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    singleValued n 1 = (riemannZeta n).re := by
  rw [singleValued_of_norm_eq_one (by omega) norm_one, polylog_one_eq_riemannZeta (by omega),
    Int.cast_natCast]
  simp [hodd]

/-- For even `n`, `Lₙ` vanishes on the real axis. On `(-∞, 1]` every principal polylogarithm is
real; on the cut `(1, ∞)`, `Im Li_{n - k}(x) = -π log^{n - k - 1} x / (n - k - 1)!` and the terms
add up to `-π log^{n - 1} x ∑_{k < n} cₖ / (n - 1 - k)!`, which vanishes as `n - 1` is odd. -/
theorem singleValued_ofReal_of_even {n : ℕ} (heven : Even n) (x : ℝ) :
    singleValued n x = 0 := by
  rw [singleValued_of_even heven, Complex.im_sum]
  rcases le_or_gt x 1 with hx | hx
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Complex.mul_im, polylog_ofReal_im _ (Or.inr hx), ← Complex.ofReal_pow]
  obtain _ | m := n
  · simp
  have hodd : Odd m := by simpa [Nat.even_add_one] using heven
  have hsum := congrArg (fun q : ℚ ↦ -π * Real.log x ^ m * (q : ℝ))
    (sum_bernoulliCoeff_div_factorial_eq_zero_of_odd hodd)
  simp only [Rat.cast_sum, Finset.mul_sum, Rat.cast_zero, mul_zero] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hcast : ((m + 1 : ℕ) : ℤ) - k = ((m + 1 - k : ℕ) : ℤ) := by omega
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith), ← Complex.ofReal_pow]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.ratCast_im,
    Complex.ratCast_re, polylog_ofReal_im_of_one_lt (by omega : 1 ≤ m + 1 - k) hx]
  rw [show m + 1 - k - 1 = m - k by omega,
    show Real.log x ^ m = Real.log x ^ (m - k) * Real.log x ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk]]
  push_cast
  ring

/-- For even `n`, `Lₙ` vanishes at `1`. -/
theorem singleValued_one_of_even {n : ℕ} (heven : Even n) : singleValued n 1 = 0 := by
  exact_mod_cast singleValued_ofReal_of_even heven 1

/-- For odd `n ≥ 2`, `Lₙ(1) = ζ(n)` is positive. -/
theorem singleValued_one_pos_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    0 < singleValued n 1 := by
  rw [singleValued_one_of_odd hn hodd]
  exact_mod_cast riemannZeta_re_pos_of_one_lt (x := n) (by exact_mod_cast hn)

/-- The trilogarithm keeps a zeta value at `1`: `L₃(1) = ζ(3)`. -/
theorem singleValued_three_one : singleValued 3 1 = (riemannZeta 3).re := by
  simpa using singleValued_one_of_odd (n := 3) (by norm_num) (by decide)

/-- **`Lₙ` on the unit circle and exponential zeta.** For `n ≥ 2` and real `a`,
`Lₙ(e^{2πia})` is the real part (odd `n`) or imaginary part (even `n`) of Mathlib's exponential
zeta function `expZeta a n = ∑_{k ≥ 1} e^{2πiak} / k^n`. -/
theorem singleValued_exp_two_pi_mul_I {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    singleValued n (Complex.exp (2 * π * Complex.I * a)) =
      if Odd n then (HurwitzZeta.expZeta a n).re else (HurwitzZeta.expZeta a n).im := by
  have h := polylog_exp_eq_expZeta (n := n) (by omega) a
  rw [Int.cast_natCast] at h
  rw [singleValued_of_norm_eq_one (by omega) (by simp [Complex.norm_exp]), h]

/-- The terms of the disc series of `Liₙ` at a point `e^{it}` of the unit circle, with the real
denominator `(k + 1)^n` split off. -/
private theorem exp_mul_I_pow_div (n k : ℕ) (t : ℝ) :
    Complex.exp (t * Complex.I) ^ (k + 1) / (k + 1 : ℂ) ^ (n : ℤ) =
      Complex.exp (((k + 1) * t : ℝ) * Complex.I) / (((k + 1) ^ n : ℝ) : ℂ) := by
  rw [← Complex.exp_natCast_mul, zpow_natCast]
  push_cast
  ring_nf

/-- **Fourier series of `Lₙ` in odd weight**: for odd `n ≥ 2` and real `t`,
`Lₙ(e^{it}) = ∑_{k ≥ 1} cos (k t) / k^n`. -/
theorem hasSum_singleValued_exp_mul_I_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (t : ℝ) :
    HasSum (fun k : ℕ ↦ cos ((k + 1) * t) / (k + 1) ^ n)
      (singleValued n (Complex.exp (t * Complex.I))) := by
  rw [singleValued_of_norm_eq_one (by omega) (by simp [Complex.norm_exp])]
  simp only [hodd, ↓reduceIte]
  refine (Complex.hasSum_re (hasSum_polylog_of_norm_le_one (n := n) (by omega)
    (z := Complex.exp (t * Complex.I)) (by simp [Complex.norm_exp]))).congr_fun fun k ↦ ?_
  rw [exp_mul_I_pow_div, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

/-- **Fourier series of `Lₙ` in even weight**: for even `n ≥ 2` and real `t`,
`Lₙ(e^{it}) = ∑_{k ≥ 1} sin (k t) / k^n`. -/
theorem hasSum_singleValued_exp_mul_I_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (t : ℝ) :
    HasSum (fun k : ℕ ↦ sin ((k + 1) * t) / (k + 1) ^ n)
      (singleValued n (Complex.exp (t * Complex.I))) := by
  rw [singleValued_of_norm_eq_one (by omega) (by simp [Complex.norm_exp])]
  simp only [Nat.not_odd_iff_even.mpr heven, ↓reduceIte]
  refine (Complex.hasSum_im (hasSum_polylog_of_norm_le_one (n := n) (by omega)
    (z := Complex.exp (t * Complex.I)) (by simp [Complex.norm_exp]))).congr_fun fun k ↦ ?_
  rw [exp_mul_I_pow_div, Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]

/-- **`Lₙ` at `-1` in odd weight**: for odd `n ≥ 2`, `Lₙ(-1) = (2^{1 - n} - 1) ζ(n)`. Unlike
the even weights, which vanish on the real axis (`singleValued_ofReal_of_even`), odd weights do not
vanish identically on the real axis, as `2^{1 - n} - 1` and `ζ(n)` are nonzero. -/
theorem singleValued_neg_one_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    singleValued n (-1) = ((2 : ℝ) ^ (1 - (n : ℤ)) - 1) * (riemannZeta n).re := by
  rw [singleValued_of_norm_eq_one (by omega) (by simp),
    polylog_neg_one_eq_mul_riemannZeta (by omega), Int.cast_natCast]
  simp only [hodd, ↓reduceIte]
  have h2 : (2 : ℂ) ^ (1 - (n : ℤ)) - 1 = ((2 ^ (1 - (n : ℤ)) - 1 : ℝ) : ℂ) := by
    simp [Complex.ofReal_zpow]
  rw [h2, Complex.re_ofReal_mul]

/-- **The trilogarithm at `-1`**: `L₃(-1) = -3 ζ(3) / 4`. -/
theorem singleValued_three_neg_one : singleValued 3 (-1) = -(3 / 4) * (riemannZeta 3).re := by
  rw [singleValued_neg_one_of_odd (n := 3) (by norm_num) (by decide)]
  norm_num

/-- **Weight two is the Bloch–Wigner function**: `L₂(z) = D(z)` for every `z`, since `c₀ = 1`,
`c₁ = -1` and `Im Li₁(z) = -arg (1 - z)`. -/
theorem singleValued_two_eq_blochWigner (z : ℂ) : singleValued 2 z = blochWigner z := by
  rw [blochWigner_eq_im_polylog_two_sub_polylog_one_mul_log,
    singleValued_of_even (n := 2) (by decide)]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-! ### The Riemann sphere -/

/-- The extension of `Lₙ` to the Riemann sphere `OnePoint ℂ`, with value `0` at `∞`. -/
noncomputable def singleValuedSphere (n : ℕ) : OnePoint ℂ → ℝ :=
  fun p ↦ p.elim 0 (singleValued n)

/-- At finite points, `singleValuedSphere n` is the planar `Lₙ`. -/
@[simp]
theorem singleValuedSphere_coe (n : ℕ) (z : ℂ) : singleValuedSphere n z = singleValued n z :=
  (rfl)

/-- At `∞`, `singleValuedSphere n` takes the value `0`. -/
@[simp]
theorem singleValuedSphere_infty (n : ℕ) : singleValuedSphere n ∞ = 0 :=
  (rfl)

end TauCeti.Polylog
