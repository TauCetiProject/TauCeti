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
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Boundary
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Conj
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Distribution
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Inversion
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Zagier's single-valued polylogarithms

For a weight `n ≥ 2`, Zagier's real single-valued polylogarithm is

`Lₙ(z) = πₙ (∑_{k < n} cₖ Li_{n - k}(z) log^k |z|)`,

where `cₖ = 2^k Bₖ / k!` are the Bernoulli coefficients `TauCeti.Polylog.bernoulliCoeff` (with
`B₁ = -1 / 2`), `Liⱼ` is the principal polylogarithm `TauCeti.Polylog.polylog` (with its lower
boundary values on the cut `(1, ∞)`), and the parity projection `πₙ` is the real part for odd `n`
and the imaginary part for even `n`. Although each `Liⱼ` is many-valued, Zagier showed that this
combination does not depend on the branch chosen, so that `Lₙ` is real analytic on `ℂ ∖ {0, 1}`,
across the cut, and continuous on the Riemann sphere. This file proves the real analyticity, from
the functional equations below; branch independence and continuity on the sphere are not proved
here. The family supplies the real regulators of odd and even weight; in weight two it is the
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

The functional equations of `Lₙ` under conjugation, inversion and the `m`-th power map hold at
every point of `ℂ`, in every weight `n ≠ 1` (conjugation in every weight). Conjugation acts on
`Lₙ` by the sign `(-1)^{n - 1}`: off the cut the Bernoulli sum commutes with conjugation, and on
the cut the even weights vanish. Inversion `z ↦ 1/z` acts by the same sign. Off `[0, 1]`,
insert Bernoulli inversion of each `Li_{n - k}` into the sum, using `log |1/z| = -log |z|`; the
Bernoulli-polynomial defect that remains has vanishing parity projection
(`TauCeti.Polylog.ite_odd_re_im_sum_bernoulliCoeff_mul_aeval_bernoulli_eq_zero`). The interval
`(0, 1)` follows by exchanging `z` and `1/z`, and the point `1` from the endpoint values.
Distribution `Lₙ(z^m) = m^{n - 1} ∑_j Lₙ(ζ^j z)` follows termwise from distribution of the
principal polylogarithms with their lower boundary values, since `log |z^m| = m log |z|`. At an
`m`-th root of unity only the term `k = 0` survives.

Off the closed ray `[1, ∞)` every principal `Liⱼ` is holomorphic, so `Lₙ` is real analytic there
except possibly at `0`. Inversion exchanges the cut `(1, ∞)` with the interval `(0, 1)`, and so
carries real analyticity to the points of the cut.

The definition is meant for `n ≥ 2`. In weight one the truncated sum is `-log |1 - z|`, which is
neither `log |z|` nor Zagier's `P₁(z) = log |z| / 2 - log |1 - z|`, whose extra term `k = n` (with
the auxiliary convention `Li₀ = -1/2`) has vanishing projection in every weight `n ≥ 2`; in weight
zero the sum is empty.

## Main definitions

* `TauCeti.Polylog.singleValued`: Zagier's single-valued polylogarithm `Lₙ : ℂ → ℝ`.
* `TauCeti.Polylog.singleValuedSphere`: its extension to `OnePoint ℂ` by `Lₙ(∞) = 0`.
* `TauCeti.Polylog.parityProj`, `TauCeti.Polylog.bernoulliSum`: the parity projection `πₙ` and the
  Bernoulli sum, with `Lₙ = πₙ ∘ (∑_{k < n} cₖ Li_{n - k} log^k |·|)`
  (`TauCeti.Polylog.singleValued_eq_parityProj`).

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
* `TauCeti.Polylog.singleValued_conj`: `Lₙ(conj z) = (-1)^{n - 1} Lₙ(z)` for every `z`.
* `TauCeti.Polylog.singleValued_inv`: `Lₙ(z) + (-1)^n Lₙ(1/z) = 0` for every `z` and `n ≠ 1`, in
  rewriting form `TauCeti.Polylog.singleValued_inv_eq`: `Lₙ(1/z) = (-1)^{n - 1} Lₙ(z)`, and
  `TauCeti.Polylog.singleValued_inv_conj`: `Lₙ(1 / conj z) = Lₙ(z)`.
* `TauCeti.Polylog.singleValued_distribution_of_isPrimitiveRoot`,
  `TauCeti.Polylog.singleValued_distribution`: `Lₙ(z^m) = m^{n - 1} ∑_{j < m} Lₙ(ζ^j z)` for
  every `z`, `m ≥ 1` and `n ≠ 1`.
* `TauCeti.Polylog.analyticAt_singleValued`, `TauCeti.Polylog.analyticOnNhd_singleValued`: `Lₙ` is
  real analytic on `ℂ ∖ {0, 1}`, the points of the cut `(1, ∞)` included; in weight two,
  `TauCeti.Polylog.analyticAt_blochWigner`.

* `TauCeti.Polylog.hasFDerivAt_singleValued` and `TauCeti.Polylog.fderiv_singleValued` give the
  real derivative on `ℂ ∖ {0, 1}` and its value in any direction. On the cut `(1, ∞)` use the
  principal lower values for the full differential. For continued values, use a single lift
  for all weights as in `TauCeti.Polylog.fderiv_singleValued_proj` in `BranchIndependence`.
  The differential is independent of that lift. The formulas include the empty sum in
  weight zero and the derivative of `-log |1 - z|` in weight one.
* `TauCeti.Polylog.fderiv_singleValued_three` expresses the trilogarithm differential through
  the single-valued dilogarithm and real logarithms.

## References

* Don Zagier, *Polylogarithms, Dedekind zeta functions and the algebraic K-theory of fields*,
  in *Arithmetic Algebraic Geometry* (Texel, 1989), Progress in Mathematics 89,
  Birkhäuser (1991), pp. 391–430, §7, (33), p. 413, and p. 414.
* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §3.1, (18)–(19), p. 57, §3.2, (20)–(24), pp. 57–58, and §3.3, (27)–(28), p. 58.
* Alexander B. Goncharov, *Explicit regulator maps on polylogarithmic motivic complexes*,
  arXiv:math/0003086, §4, Proposition 4.1 and Lemma 4.2.
* Alexander B. Goncharov and Daniil Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, arXiv:1803.08585, §1.1, (1), p. 3.
-/

public section

open Finset Real
open scoped ComplexConjugate OnePoint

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

/-- Zagier's parity projection `πₙ : ℂ →L[ℝ] ℝ`: the real part in odd weight `n`, the imaginary
part in even weight `n`. As a continuous `ℝ`-linear map it is additive, commutes with finite sums
and real scalars, and is continuous, through the generic `ContinuousLinearMap` API. -/
noncomputable def parityProj (n : ℕ) : ℂ →L[ℝ] ℝ :=
  if Odd n then Complex.reCLM else Complex.imCLM

/-- Evaluating the parity projection. -/
theorem parityProj_apply (n : ℕ) (w : ℂ) : parityProj n w = if Odd n then w.re else w.im := by
  unfold parityProj
  split_ifs <;> simp only [Complex.reCLM_apply, Complex.imCLM_apply]

/-- In odd weight the parity projection is the real part. -/
@[simp]
theorem parityProj_of_odd {n : ℕ} (hn : Odd n) (w : ℂ) : parityProj n w = w.re := by
  simp [parityProj_apply, hn]

/-- In even weight the parity projection is the imaginary part. -/
@[simp]
theorem parityProj_of_even {n : ℕ} (hn : Even n) (w : ℂ) : parityProj n w = w.im := by
  simp [parityProj_apply, Nat.not_odd_iff_even.mpr hn]

/-- The parity projection commutes with multiplication by a real number. -/
@[simp]
theorem parityProj_ofReal_mul (n : ℕ) (r : ℝ) (w : ℂ) :
    parityProj n ((r : ℂ) * w) = r * parityProj n w := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

/-- The complex Bernoulli sum `∑_{k < n} cₖ Li_{n - k}(z) log^k |z|` of the principal
polylogarithms, whose parity projection is `Lₙ(z)` (`singleValued_eq_parityProj`). -/
noncomputable def bernoulliSum (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range n, (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k

/-- Unfolding the Bernoulli sum. -/
theorem bernoulliSum_def (n : ℕ) (z : ℂ) :
    bernoulliSum n z =
      ∑ k ∈ range n, (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k :=
  (rfl)

/-- `Lₙ(z)` is the parity projection `πₙ` of the Bernoulli sum. -/
theorem singleValued_eq_parityProj (n : ℕ) (z : ℂ) :
    singleValued n z = parityProj n (bernoulliSum n z) := by
  rw [singleValued_def, parityProj_apply, bernoulliSum_def]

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

/-! ### Conjugation, inversion and distribution -/

/-- **Conjugation parity**: `Lₙ(conj z) = (-1)^{n - 1} Lₙ(z)` for every `z ∈ ℂ` and every weight
`n`, including the cut `(1, ∞)`. -/
@[simp]
theorem singleValued_conj (n : ℕ) (z : ℂ) :
    singleValued n (conj z) = (-1) ^ (n - 1) * singleValued n z := by
  -- Off the cut the Bernoulli sum commutes with conjugation.
  by_cases hz : z.im ≠ 0 ∨ z.re ≤ 1
  · have hS : bernoulliSum n (conj z) = conj (bernoulliSum n z) := by
      simp only [bernoulliSum, map_sum, map_mul, map_pow, Complex.conj_ofReal, map_ratCast,
        Complex.norm_conj, polylog_conj _ (Or.inr hz)]
    rw [singleValued_eq_parityProj, singleValued_eq_parityProj, hS, parityProj_apply,
      parityProj_apply]
    obtain _ | n := n
    · simp [bernoulliSum]
    rcases Nat.even_or_odd n with hn | hn
    · simp [hn.add_one, hn.neg_one_pow]
    · simp [Nat.not_odd_iff_even.mpr hn.add_one, hn.neg_one_pow]
  -- On the cut `conj z = z`, and even weights vanish there.
  · simp only [not_or, not_not, not_le] at hz
    rw [Complex.conj_eq_iff_im.mpr hz.1]
    rcases Nat.even_or_odd n with hn | hn
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz.1])
      rw [hzr, singleValued_ofReal_of_even hn, mul_zero]
    · rw [(Nat.Odd.sub_odd hn odd_one).neg_one_pow, one_mul]

/-- Inversion of `Lₙ` off `[0, 1]`, from Bernoulli inversion of each `Li_{n - k}` and the parity
cancellation of the Bernoulli-polynomial defect. -/
private theorem singleValued_add_neg_one_pow_mul_inv_of_not_mem {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : ¬(z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1)) :
    singleValued n z + (-1) ^ n * singleValued n z⁻¹ = 0 := by
  set L := Complex.log (-z)
  have hLre : ((L.re : ℝ) : ℂ) = (Real.log ‖z‖ : ℂ) := by simp [L, Complex.log_re]
  have hinv : Real.log ‖z⁻¹‖ = -Real.log ‖z‖ := by rw [norm_inv, Real.log_inv]
  have key : bernoulliSum n z + (-1 : ℂ) ^ n * bernoulliSum n z⁻¹ =
      ∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
        (-(2 * π * Complex.I) ^ (n - k) / ((n - k).factorial : ℂ) *
          Polynomial.aeval ((1 / 2 : ℂ) + L / (2 * π * Complex.I))
            (Polynomial.bernoulli (n - k))) * (L.re : ℂ) ^ k := by
    rw [bernoulliSum, bernoulliSum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk : k < n := mem_range.mp hk
    have hcast : (n : ℤ) - k = ((n - k : ℕ) : ℤ) := by omega
    have hpow : (-1 : ℂ) ^ n * (-(Real.log ‖z‖ : ℂ)) ^ k =
        (-1) ^ (n - k) * (Real.log ‖z‖ : ℂ) ^ k := by
      rw [neg_pow ((Real.log ‖z‖ : ℝ) : ℂ), ← mul_assoc, ← pow_add,
        show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
      simp
    rw [hcast, hLre, ← polylog_inversion (n - k) hz, hinv, Complex.ofReal_neg]
    linear_combination ((bernoulliCoeff k : ℂ) * polylog ((n - k : ℕ) : ℤ) z⁻¹) * hpow
  have hv := ite_odd_re_im_sum_bernoulliCoeff_mul_aeval_bernoulli_eq_zero hn L
  dsimp only at hv
  rw [← key] at hv
  have hreal : (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by norm_num
  rw [← parityProj_apply, hreal, map_add, parityProj_ofReal_mul] at hv
  rwa [singleValued_eq_parityProj, singleValued_eq_parityProj]

/-- **Inversion**: in every weight `n ≠ 1` and for every `z ∈ ℂ`, `Lₙ(z) + (-1)^n Lₙ(1/z) = 0`,
so `L₂(1/z) = -L₂(z)` and `L₃(1/z) = L₃(z)`. At `0` it holds with `0⁻¹ = 0`. In weight one it
fails: `L₁(z) - L₁(1/z) = -log |z|` for `z ≠ 0`. -/
theorem singleValued_inv {n : ℕ} (hn : n ≠ 1) (z : ℂ) :
    singleValued n z + (-1) ^ n * singleValued n z⁻¹ = 0 := by
  obtain rfl | hn : n = 0 ∨ 2 ≤ n := by omega
  · simp [singleValued_def]
  -- Off `[0, 1]` this is Bernoulli inversion; on `(0, 1)` exchange `z` and `1/z`; at `0` and `1`
  -- use the endpoint values.
  by_cases hz : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1
  swap
  · exact singleValued_add_neg_one_pow_mul_inv_of_not_mem hn hz
  obtain ⟨him, h0, h1⟩ := hz
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rcases h0.eq_or_lt with h0 | h0
  · rw [hzr, ← h0]
    simp
  rcases h1.eq_or_lt with h1 | h1
  · rw [hzr, h1, Complex.ofReal_one, inv_one]
    rcases Nat.even_or_odd n with he | ho
    · simp [singleValued_one_of_even he]
    · simp [ho.neg_one_pow]
  have hw : ¬(z⁻¹.im = 0 ∧ 0 ≤ z⁻¹.re ∧ z⁻¹.re ≤ 1) := by
    rw [hzr, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact fun h ↦ (one_lt_inv₀ h0 |>.mpr h1).not_ge h.2.2
  have h := singleValued_add_neg_one_pow_mul_inv_of_not_mem hn hw
  rw [inv_inv] at h
  have h2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1 : ℝ) ^ n * h - singleValued n z * h2

/-- **Inversion** in rewriting form: in every weight `n ≠ 1` and for every `z ∈ ℂ`,
`Lₙ(1/z) = (-1)^{n - 1} Lₙ(z)`, the same sign as under conjugation. -/
@[simp]
theorem singleValued_inv_eq {n : ℕ} (hn : n ≠ 1) (z : ℂ) :
    singleValued n z⁻¹ = (-1) ^ (n - 1) * singleValued n z := by
  obtain rfl | hn0 := eq_or_ne n 0
  · simp [singleValued_def]
  have h := singleValued_inv hn z
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_succ] at h
  rw [Nat.add_sub_cancel]
  linear_combination -(-1 : ℝ) ^ m * h - singleValued (m + 1) z⁻¹ * h2

/-- **Reflection in the unit circle**: in every weight `n ≠ 1` and for every `z ∈ ℂ`,
`Lₙ(1 / conj z) = Lₙ(z)`, since conjugation and inversion both act by the sign `(-1)^{n - 1}`. -/
theorem singleValued_inv_conj {n : ℕ} (hn : n ≠ 1) (z : ℂ) :
    singleValued n (conj z)⁻¹ = singleValued n z := by
  rw [singleValued_inv_eq hn, singleValued_conj, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- **Distribution** over the powers of a primitive `m`-th root of unity: in every weight `n ≠ 1`,
for `m ≠ 0` and every `z ∈ ℂ`, `Lₙ(z^m) = m^{n - 1} ∑_{j < m} Lₙ(ζ^j z)`. In weight one it fails
at `z = 1`, `m = 2`. -/
theorem singleValued_distribution_of_isPrimitiveRoot {n : ℕ} (hn : n ≠ 1) {m : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) (z : ℂ) :
    singleValued n (z ^ m) = (m : ℝ) ^ (n - 1) * ∑ j ∈ range m, singleValued n (ζ ^ j * z) := by
  obtain rfl | hn : n = 0 ∨ 2 ≤ n := by omega
  · simp [singleValued_def]
  have hnorm (j : ℕ) : ‖ζ ^ j * z‖ = ‖z‖ := by
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hm, one_pow, one_mul]
  have hlog : Real.log ‖z ^ m‖ = m * Real.log ‖z‖ := by rw [norm_pow, Real.log_pow]
  -- Since `log |z^m| = m log |z|`, the `k`-th term of the Bernoulli sum gains the factor
  -- `m^k m^{n - k - 1} = m^{n - 1}` from the distribution of `Li_{n - k}`. At an `m`-th root of
  -- unity only the term `k = 0` survives, and `Liₙ` with `n ≥ 2` is finite at `1`.
  have key : bernoulliSum n (z ^ m) =
      (((m : ℝ) ^ (n - 1) : ℝ) : ℂ) * ∑ j ∈ range m, bernoulliSum n (ζ ^ j * z) := by
    simp only [bernoulliSum, hnorm, hlog]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk : k < n := mem_range.mp hk
    have hpow : (m : ℂ) ^ ((n : ℤ) - k - 1) * (m : ℂ) ^ k = (((m : ℝ) ^ (n - 1) : ℝ) : ℂ) := by
      rw [show (n : ℤ) - k - 1 = ((n - k - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← pow_add,
        show n - k - 1 + k = n - 1 by omega]
      norm_num
    have hd : (Real.log ‖z‖ : ℂ) ^ k = 0 ∨ polylog ((n : ℤ) - k) (z ^ m) =
        (m : ℂ) ^ ((n : ℤ) - k - 1) * ∑ j ∈ range m, polylog ((n : ℤ) - k) (ζ ^ j * z) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Or.inr (polylog_distribution_of_isPrimitiveRoot _ hζ hm (Or.inr (by omega)))
      by_cases hℓ : Real.log ‖z‖ = 0
      · exact Or.inl (by simp [hℓ, hk0.ne'])
      refine Or.inr (polylog_distribution_of_isPrimitiveRoot _ hζ hm (Or.inl fun h ↦ hℓ ?_))
      have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
      rw [(pow_eq_one_iff_of_nonneg (norm_nonneg z) hm).mp h1, Real.log_one]
    rcases hd with h0 | hd
    · simp [Complex.ofReal_mul, mul_pow, h0]
    · rw [hd, ← hpow, Complex.ofReal_mul, Complex.ofReal_natCast, mul_pow, mul_sum, mul_sum,
        mul_sum, sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
  simp only [singleValued_eq_parityProj, key, parityProj_ofReal_mul, map_sum]

/-- **Distribution** over the standard `m`-th roots of unity: in every weight `n ≠ 1`, for `0 < m`
and every `z ∈ ℂ`, `Lₙ(z^m) = m^{n - 1} ∑_{j < m} Lₙ(e^{2πij/m} z)`. -/
theorem singleValued_distribution {n : ℕ} (hn : n ≠ 1) (m : ℕ) (hm : 0 < m) (z : ℂ) :
    singleValued n (z ^ m) = (m : ℝ) ^ (n - 1) *
      ∑ j ∈ range m, singleValued n (Complex.exp (2 * π * Complex.I * j / m) * z) := by
  rw [singleValued_distribution_of_isPrimitiveRoot hn (Complex.isPrimitiveRoot_exp m hm.ne')
    hm.ne']
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_natCast_mul]
  ring_nf

/- Distribution at `z = 1` with `m = 2` gives `ζ(3) = 4 (ζ(3) + L₃(-1))`, the relation that pins
`L₃(-1) = -3 ζ(3) / 4`. -/
example : singleValued 3 1 = 4 * (singleValued 3 1 + singleValued 3 (-1)) := by
  have h := singleValued_distribution_of_isPrimitiveRoot (n := 3) (by norm_num)
    (IsPrimitiveRoot.neg_one_iff.mpr (by norm_num : (2 : ℂ) ≠ 0)) two_ne_zero 1
  norm_num [Finset.sum_range_succ] at h
  exact h

/-! ### Real analyticity -/

/-- Off the cut `[1, ∞)` and away from `0`, `Lₙ` is real analytic, as a polynomial in holomorphic
functions and `log |z|`. -/
private theorem analyticAt_singleValued_of_one_sub_mem_slitPlane (n : ℕ) {z : ℂ} (hz₀ : z ≠ 0)
    (hz : 1 - z ∈ Complex.slitPlane) : AnalyticAt ℝ (singleValued n) z := by
  have hlog' : AnalyticAt ℝ (fun w : ℂ ↦ Real.log ‖w‖) z := by
    simpa using (contDiffAt_log_norm_sub (n := ⊤) hz₀).analyticAt
  have hlog : AnalyticAt ℝ (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ)) z :=
    (Complex.ofRealCLM.analyticAt _).comp hlog'
  have hsum : AnalyticAt ℝ (bernoulliSum n) z := by
    rw [funext (bernoulliSum_def n)]
    exact Finset.analyticAt_fun_sum _ fun k _ ↦
      (analyticAt_const.mul (analyticAt_polylog _ hz).restrictScalars).mul (hlog.pow k)
  rw [funext (singleValued_eq_parityProj n)]
  exact ((parityProj n).analyticAt _).comp hsum

/-- **Real analyticity of Zagier's single-valued polylogarithms.** `Lₙ` is real analytic at every
`z ≠ 0, 1`, the points of the cut `(1, ∞)` included, where the principal `Liₙ` jumps. At `0` it need
not be: `L₂` is not differentiable there. -/
theorem analyticAt_singleValued (n : ℕ) {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    AnalyticAt ℝ (singleValued n) z := by
  by_cases hz : 1 - z ∈ Complex.slitPlane
  · exact analyticAt_singleValued_of_one_sub_mem_slitPlane n hz₀ hz
  obtain rfl | hn := eq_or_ne n 1
  · -- In weight one `L₁(z) = -log |1 - z|`, with no cut at all.
    have h : AnalyticAt ℝ (fun w : ℂ ↦ -Real.log ‖w - 1‖) z :=
      (contDiffAt_log_norm_sub (n := ⊤) hz₁).analyticAt.neg
    refine h.congr (.of_forall fun w ↦ ?_)
    simp [singleValued_def, norm_sub_rev w 1, Complex.log_re]
  -- In the other weights use `Lₙ(z) = (-1)^(n - 1) Lₙ(1/z)`, where `1/z ∈ (0, 1)` is off the cut.
  have hz' : 1 - z⁻¹ ∈ Complex.slitPlane := by
    rw [one_sub_inv_mem_slitPlane_iff]
    rintro ⟨t, ht, rfl⟩
    refine hz ((Complex.one_sub_mem_slitPlane_iff _).mpr ⟨.inr ?_, hz₁⟩)
    simpa using ht.2
  have hinv : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) z := analyticAt_inv hz₀
  have h := (analyticAt_singleValued_of_one_sub_mem_slitPlane n (inv_ne_zero hz₀) hz').comp
    (hinv.restrictScalars (𝕜 := ℝ))
  refine (analyticAt_const (v := (-1 : ℝ) ^ (n - 1)).mul h).congr (.of_forall fun w ↦ ?_)
  simpa using (singleValued_inv_eq hn w⁻¹).symm

/-- `Lₙ` is real analytic on `ℂ ∖ {0, 1}`, across the classical cut `(1, ∞)`. -/
theorem analyticOnNhd_singleValued (n : ℕ) : AnalyticOnNhd ℝ (singleValued n) {0, 1}ᶜ :=
  fun _ hz ↦ analyticAt_singleValued n (fun h ↦ hz (.inl h)) fun h ↦ hz (.inr h)

/-- The Bloch–Wigner function is real analytic at every `z ≠ 0, 1`, the points of the cut `(1, ∞)`
included. -/
theorem analyticAt_blochWigner {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    AnalyticAt ℝ blochWigner z := by
  rw [← funext singleValued_two_eq_blochWigner]
  exact analyticAt_singleValued 2 hz₀ hz₁

/-! ### Real differentials -/

open Filter Topology

/-- The real linear map obtained by differentiating the Bernoulli sum at `z`.
For `k < n`, `L k` is the value of the weight `n - k` term and `a k` its Euler derivative.
The first sum differentiates the polylogarithms and the second the powers of `log ‖z‖`. -/
noncomputable def singleValuedDifferential (n : ℕ) (z : ℂ) (L a : ℕ → ℂ) : ℂ →L[ℝ] ℝ :=
  let q := z⁻¹ • ContinuousLinearMap.id ℝ ℂ
  (parityProj n).comp
    ((∑ k ∈ range n, ((bernoulliCoeff k : ℂ) * a k * (Real.log ‖z‖ : ℂ) ^ k) • q) +
      ∑ k ∈ Icc 1 (n - 1), ((k : ℂ) * (bernoulliCoeff k : ℂ) * L k *
        (Real.log ‖z‖ : ℂ) ^ (k - 1)) • Complex.ofRealCLM.comp (Complex.reCLM.comp q))

/-- Evaluate the differential of the Bernoulli sum in direction `v`. -/
@[simp]
theorem singleValuedDifferential_apply (n : ℕ) (z : ℂ) (L a : ℕ → ℂ) (v : ℂ) :
    singleValuedDifferential n z L a v = parityProj n
      ((∑ k ∈ range n, (bernoulliCoeff k : ℂ) * a k * (Real.log ‖z‖ : ℂ) ^ k * (v / z)) +
        ∑ k ∈ Icc 1 (n - 1), (k : ℂ) * (bernoulliCoeff k : ℂ) * L k *
          (Real.log ‖z‖ : ℂ) ^ (k - 1) * ((v / z).re : ℂ)) := by
  simp [singleValuedDifferential, sum_apply, inv_mul_eq_div]

/-- Differentiate a local Bernoulli expression. The term indexed by `k` uses `f k` of
weight `n - k`, with Euler derivative `a k` at the point in question. -/
theorem hasFDerivAt_singleValued_of_eventuallyEq (n : ℕ) {z : ℂ} (hz : z ≠ 0)
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ)
    (he : ∀ᶠ w in 𝓝 z, singleValued n w = parityProj n
      (∑ k ∈ range n, (bernoulliCoeff k : ℂ) * f k w * (Real.log ‖w‖ : ℂ) ^ k))
    (hd : ∀ k < n, HasDerivAt (f k) (a k / z) z) :
    HasFDerivAt (singleValued n) (singleValuedDifferential n z (fun k ↦ f k z) a) z := by
  have hl : HasFDerivAt (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ))
      (Complex.ofRealCLM.comp ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z)) z := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_log_norm_of_ne hz)
  have ht (k : ℕ) (hk : k ∈ range n) :=
    (((hd k (mem_range.mp hk)).hasFDerivAt.restrictScalars ℝ).const_mul
      (bernoulliCoeff k : ℂ)).mul (hl.pow k)
  have hs := HasFDerivAt.fun_sum ht
  refine (((parityProj n).hasFDerivAt.comp z hs).congr_of_eventuallyEq he).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, sum_apply, singleValuedDifferential_apply]
  congr 1
  -- The logarithmic derivative term at index zero vanishes.
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, ← sum_Icc_zero_eq_sum_Icc_one (by simp),
      ← Nat.range_succ_eq_Icc_zero, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [Complex.inner, Complex.sq_norm, nsmul_eq_mul, div_eq_mul_inv]
    ring

/-- The real Fréchet derivative of `Lₙ` on `ℂ ∖ {0, 1}` in principal values.
On the cut `(1, ∞)` the principal lower values give the full derivative. -/
theorem hasFDerivAt_singleValued (n : ℕ) {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    HasFDerivAt (singleValued n) (singleValuedDifferential n z
      (fun k ↦ polylog ((n : ℤ) - k) z) (fun k ↦ polylog ((n : ℤ) - k - 1) z)) z := by
  let D (w : ℂ) := singleValuedDifferential n w
    (fun k ↦ polylog ((n : ℤ) - k) w) (fun k ↦ polylog ((n : ℤ) - k - 1) w)
  have hoff (w : ℂ) (hw : w ≠ 0) (hs : 1 - w ∈ Complex.slitPlane) :
      HasFDerivAt (singleValued n) (D w) w :=
    hasFDerivAt_singleValued_of_eventuallyEq n hw (fun k ↦ polylog ((n : ℤ) - k))
      (fun k ↦ polylog ((n : ℤ) - k - 1) w)
      (.of_forall fun u ↦ by rw [singleValued_eq_parityProj, bernoulliSum_def])
      (fun _ _ ↦ hasDerivAt_polylog _ hs hw)
  by_cases hs : 1 - z ∈ Complex.slitPlane
  · exact hoff z hz₀ hs
  have him : z.im = 0 := by simpa using Complex.im_eq_zero_of_notMem_slitPlane hs
  let s := {w : ℂ | w.im < 0}
  have : (𝓝[s] z).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [Complex.closure_setOfPred_im_lt]
    exact him.le
  have hc := (analyticAt_singleValued n hz₀ hz₁).contDiffAt (n := 1)
  refine (hc.differentiableAt one_ne_zero).hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hD : ContinuousWithinAt (fun w ↦ D w v) s z := by
    have hp (j : ℤ) : ContinuousWithinAt (polylog j) s z :=
      (continuousWithinAt_polylog_im_nonpos j (.inl hz₁)).mono fun _ hw ↦ hw.out.le
    have hl : ContinuousAt (fun w : ℂ ↦ Real.log ‖w‖) z :=
      (hasFDerivAt_log_norm_of_ne hz₀).continuousAt
    simp only [D, singleValuedDifferential_apply]
    apply (parityProj n).continuous.continuousAt.comp_continuousWithinAt
    apply ContinuousWithinAt.add <;> refine tendsto_finsetSum _ fun k _ ↦ ?_
    · exact ((((hp _).const_mul _).mul (hl.ofReal.continuousWithinAt.pow _)).mul
        (continuousWithinAt_const.div continuousWithinAt_id hz₀))
    · exact ((((hp _).const_mul _).mul (hl.ofReal.continuousWithinAt.pow _)).mul
        (continuousWithinAt_const.div continuousWithinAt_id hz₀).re.ofReal)
  refine tendsto_nhds_unique_of_eventuallyEq
    (((hc.continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := v))).continuousWithinAt (s := s)) hD ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w.im ≠ 0 := hw.out.ne
  exact congrArg (· v) (hoff w (fun h ↦ hw' (by simp [h]))
    (Complex.mem_slitPlane_iff.mpr (.inr (by simpa using hw')))).fderiv

/-- **Real differential of Zagier's single-valued polylogarithm** at `z ∈ ℂ ∖ {0, 1}` in
direction `v`, in terms of principal polylogarithms. At a point of the cut `(1, ∞)` the principal
lower values give the full differential in every direction. -/
theorem fderiv_singleValued (n : ℕ) {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) (v : ℂ) :
    fderiv ℝ (singleValued n) z v = parityProj n
      ((∑ k ∈ range n, (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k - 1) z *
          (Real.log ‖z‖ : ℂ) ^ k * (v / z)) +
        ∑ k ∈ Icc 1 (n - 1), (k : ℂ) * (bernoulliCoeff k : ℂ) * polylog ((n : ℤ) - k) z *
          (Real.log ‖z‖ : ℂ) ^ (k - 1) * ((v / z).re : ℂ)) := by
  rw [(hasFDerivAt_singleValued n hz₀ hz₁).fderiv, singleValuedDifferential_apply]

/-- The real Fréchet derivative of the single-valued trilogarithm on `ℂ ∖ {0, 1}`,
expressed through the single-valued dilogarithm and real logarithms. -/
theorem hasFDerivAt_singleValued_three {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    HasFDerivAt (singleValued 3)
      ((-singleValued 2 z) • Complex.imCLM.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ) +
        (Real.log ‖z‖ * Real.log ‖1 - z‖ / 3) •
          Complex.reCLM.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ) +
        (Real.log ‖z‖ ^ 2 / 3) •
          Complex.reCLM.comp ((1 - z)⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
  refine (hasFDerivAt_singleValued 3 hz₀ hz₁).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [singleValuedDifferential_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul,
    inv_mul_eq_div]
  rw [singleValued_two_eq_blochWigner,
    blochWigner_eq_im_polylog_two_sub_polylog_one_mul_log, ← div_mul_div_cancel₀' hz₀ (1 - z) v]
  norm_num [sum_range_succ, parityProj_of_odd (by decide : Odd 3),
    show Icc 1 (2 : ℕ) = {1, 2} by decide,
    Complex.log_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
  ring

/-- The differential of the single-valued trilogarithm away from `0` and `1`.
The dilogarithm terms combine into `L₂`, including on the principal cut. -/
theorem fderiv_singleValued_three {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) (v : ℂ) :
    fderiv ℝ (singleValued 3) z v =
      -singleValued 2 z * (v / z).im +
        Real.log ‖z‖ * Real.log ‖1 - z‖ / 3 * (v / z).re +
        Real.log ‖z‖ ^ 2 / 3 * (v / (1 - z)).re := by
  rw [(hasFDerivAt_singleValued_three hz₀ hz₁).fderiv]
  simp [inv_mul_eq_div]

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
