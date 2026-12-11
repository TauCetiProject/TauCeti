/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.SpecialFunctions.Mathieu.BasicSolutions
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Fourier series of Floquet solutions of Mathieu's equation

A Floquet solution of Mathieu's equation `w'' + (a - 2q cos 2z) w = 0` with characteristic
exponent `ν` is a solution with `w(z + π) = e^{iπν} w(z)`. Then `e^{-iνz} w(z)` is `π`-periodic,
and `w` is the sum of its Fourier series

`w(z) = ∑_{n ∈ ℤ} c_n e^{i(ν+2n)z}`,

whose coefficients satisfy the three-term recurrence
`(a - (ν + 2n)²) c_n - q (c_{n-1} + c_{n+1}) = 0` (DLMF 28.2.19, where `c_n` is written `c_{2n}`).
Conversely, a nontrivial absolutely summable solution of the recurrence (DLMF 28.2.20) is the
coefficient sequence of a nontrivial Floquet solution. This is the Fourier-analytic description of
Floquet solutions on which Ince's theorem on the coexistence of periodic solutions and the
Fourier coefficients of the Mathieu functions rest.

## Main definitions

* `TauCeti.IsMathieuRecurrence a q ν c`: `c : ℤ → ℂ` solves the recurrence DLMF 28.2.19.

## Main results

* `TauCeti.IsMathieuRecurrence.exists_norm_le_mul_pow`: a bounded solution of the recurrence
  decays faster than every geometric sequence, `‖c_n‖ ≤ C r^{|n|}` for every `r > 0`.
* `TauCeti.IsMathieuRecurrence.isMathieuSolution_tsum`: for a bounded solution `c` of the
  recurrence, `∑ c_n e^{i(ν+2n)z}` is an entire solution of Mathieu's equation, and
  `TauCeti.tsum_mul_cexp_add_pi` shows that it is a Floquet solution with exponent `ν`.
* `TauCeti.fourierCoeffOn_tsum_mul_cexp`: the `c_n` are the Fourier coefficients on `[0, π]` of
  `e^{-iνx} ∑ c_n e^{i(ν+2n)x}`.
* `TauCeti.IsMathieuSolution.isMathieuRecurrence_fourierCoeffOn`: the Fourier coefficients on
  `[0, π]` of `e^{-iνx} w(x)`, for a Floquet solution `w`, solve the recurrence;
  `TauCeti.IsMathieuSolution.exists_norm_fourierCoeffOn_le` and
  `TauCeti.IsMathieuSolution.summable_norm_fourierCoeffOn` give their decay and summability.
* `TauCeti.IsMathieuSolution.hasSum_fourierCoeffOn_mul_cexp`,
  `TauCeti.IsMathieuSolution.summable_norm_fourierCoeffOn_mul_cexp`,
  `TauCeti.IsMathieuSolution.tendstoLocallyUniformly_fourierCoeffOn_mul_cexp`: a Floquet solution is
  the sum of its Fourier series, which converges absolutely, and locally uniformly on `ℂ`.
* `TauCeti.exists_mathieuFloquet_iff_exists_isMathieuRecurrence`: a nontrivial Floquet solution
  with exponent `ν` exists iff the recurrence has a nontrivial absolutely summable solution.

## Implementation notes

The recurrence for the coefficients of a Floquet solution `w` comes from Green's identity: with
`E(x) = e^{-i(ν+2n)x}`, the function `w' E - w E'` has derivative `w'' E - w E''`, and it takes the
same value at `0` and `π` because `w` and `E` pick up inverse factors over a period. For the
converse, the recurrence gives `‖c_n‖ ≤ (r/2)(‖c_{n-1}‖ + ‖c_{n+1}‖)` for `|n|` large, so a bounded
solution decays faster than every geometric sequence, by induction; the series then converges
locally uniformly on `ℂ` and can be differentiated termwise. A Floquet solution and the sum of its
Fourier series have the same Fourier coefficients on `[0, π]`, so they agree on `[0, π]`, have the
same Cauchy data at `π/2`, and are equal by uniqueness for Mathieu's equation.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§19.4, 19.41, pp. 412–414.
* *NIST Digital Library of Mathematical Functions*, §28.2(iv), equations 28.2.14 and
  28.2.18–28.2.20.
-/

public section

open Complex Filter Topology Set
open scoped Real

namespace TauCeti

variable {a q ν : ℂ} {c : ℤ → ℂ} {w : ℂ → ℂ}

/-- `c : ℤ → ℂ` solves the three-term recurrence `(a - (ν + 2n)²) c_n - q (c_{n-1} + c_{n+1}) = 0`
of DLMF 28.2.19 (where `c_n` is written `c_{2n}`): the recurrence of the Fourier coefficients of a
Floquet solution `∑ c_n e^{i(ν+2n)z}` of Mathieu's equation. -/
def IsMathieuRecurrence (a q ν : ℂ) (c : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, (a - (ν + 2 * n) ^ 2) * c n - q * (c (n - 1) + c (n + 1)) = 0

/-- Unfolding `IsMathieuRecurrence`. -/
theorem isMathieuRecurrence_def : IsMathieuRecurrence a q ν c ↔
    ∀ n : ℤ, (a - (ν + 2 * n) ^ 2) * c n - q * (c (n - 1) + c (n + 1)) = 0 :=
  Iff.rfl

section Decay

private lemma norm_two_mul_intCast (n : ℤ) : ‖(2 : ℂ) * n‖ = 2 * n.natAbs := by
  rw [norm_mul, Complex.norm_two, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

private lemma norm_add_two_mul_intCast_le (ν : ℂ) (n : ℤ) :
    ‖ν + 2 * n‖ ≤ ‖ν‖ + 2 * n.natAbs :=
  (norm_add_le _ _).trans_eq (by rw [norm_two_mul_intCast])

private lemma two_mul_natAbs_le_norm_add (ν : ℂ) (n : ℤ) :
    2 * n.natAbs ≤ ‖ν + 2 * n‖ + ‖ν‖ := by
  have h := norm_sub_le (ν + 2 * n) ν
  rwa [add_sub_cancel_left, norm_two_mul_intCast] at h

/-- For `|n|` large, the coefficient `a - (ν + 2n)²` of the recurrence dominates `2‖q‖ / r`. -/
private lemma two_mul_norm_le_mul_norm_sub_sq {r : ℝ} (hr : 0 < r) {n : ℤ}
    (hn : ⌈‖ν‖ + ‖a‖ + 2 * ‖q‖ / r⌉₊ + 1 ≤ n.natAbs) :
    2 * ‖q‖ ≤ r * ‖a - (ν + 2 * n) ^ 2‖ ∧ 0 < ‖a - (ν + 2 * n) ^ 2‖ := by
  have h1 : ‖ν‖ + ‖a‖ + 2 * ‖q‖ / r + 1 ≤ n.natAbs := by
    have hc := Nat.le_ceil (‖ν‖ + ‖a‖ + 2 * ‖q‖ / r)
    have hn' : ((⌈‖ν‖ + ‖a‖ + 2 * ‖q‖ / r⌉₊ + 1 : ℕ) : ℝ) ≤ n.natAbs := by exact_mod_cast hn
    push_cast at hn'
    linarith
  have hq : 0 ≤ 2 * ‖q‖ / r := by positivity
  have h2 := two_mul_natAbs_le_norm_add ν n
  have h3 : ‖ν‖ + ‖a‖ + 2 * ‖q‖ / r + 1 ≤ ‖ν + 2 * n‖ := by
    linarith [norm_nonneg ν, norm_nonneg a]
  have h4 : ‖ν + 2 * n‖ ≤ ‖ν + 2 * n‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h5 : ‖ν + 2 * n‖ ^ 2 - ‖a‖ ≤ ‖a - (ν + 2 * n) ^ 2‖ := by
    rw [norm_sub_rev, ← norm_pow]
    exact norm_sub_norm_le _ _
  have h6 : 2 * ‖q‖ / r + 1 ≤ ‖a - (ν + 2 * n) ^ 2‖ := by linarith [norm_nonneg ν]
  have h7 : r * (2 * ‖q‖ / r) = 2 * ‖q‖ := by field_simp
  refine ⟨?_, by linarith [h6]⟩
  nlinarith [h6, h7]

/-- **Decay of bounded solutions of the recurrence.** A bounded solution `c` of the recurrence
DLMF 28.2.19 decays faster than every geometric sequence: for every `r > 0` there is `C` with
`‖c_n‖ ≤ C r^{|n|}` for all `n`. -/
theorem IsMathieuRecurrence.exists_norm_le_mul_pow (h : IsMathieuRecurrence a q ν c) {M : ℝ}
    (hM : ∀ n, ‖c n‖ ≤ M) {r : ℝ} (hr : 0 < r) : ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs := by
  wlog hr1 : r ≤ 1 generalizing r
  · obtain ⟨C, hC⟩ := this one_pos le_rfl
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    refine ⟨C, fun n ↦ (hC n).trans ?_⟩
    rw [one_pow, mul_one]
    exact le_mul_of_one_le_right hC0 (one_le_pow₀ (by linarith))
  set N₀ : ℕ := ⌈‖ν‖ + ‖a‖ + 2 * ‖q‖ / r⌉₊ + 1
  set M' := max M 0
  -- If `|n| ≥ N₀ + k`, then `‖c n‖ ≤ M' r^k`, by induction on `k`.
  have key (k : ℕ) : ∀ n : ℤ, N₀ + k ≤ n.natAbs → ‖c n‖ ≤ M' * r ^ k := by
    induction k with
    | zero => exact fun n _ ↦ by rw [pow_zero, mul_one]; exact (hM n).trans (le_max_left _ _)
    | succ k ih =>
      intro n hn
      obtain ⟨hq, hpos⟩ := two_mul_norm_le_mul_norm_sub_sq (a := a) (q := q) (ν := ν) hr
        (n := n) (by omega)
      have hm := ih (n - 1) (by omega)
      have hp := ih (n + 1) (by omega)
      have hrec : ‖a - (ν + 2 * n) ^ 2‖ * ‖c n‖ = ‖q‖ * ‖c (n - 1) + c (n + 1)‖ := by
        rw [← norm_mul, ← norm_mul, sub_eq_zero.1 (h n)]
      refine le_of_mul_le_mul_left ?_ hpos
      calc ‖a - (ν + 2 * n) ^ 2‖ * ‖c n‖ = ‖q‖ * ‖c (n - 1) + c (n + 1)‖ := hrec
        _ ≤ ‖q‖ * (M' * r ^ k + M' * r ^ k) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hm hp)
        _ = 2 * ‖q‖ * (M' * r ^ k) := by ring
        _ ≤ r * ‖a - (ν + 2 * n) ^ 2‖ * (M' * r ^ k) := by gcongr
        _ = ‖a - (ν + 2 * n) ^ 2‖ * (M' * r ^ (k + 1)) := by ring
  refine ⟨M' * (r ^ N₀)⁻¹, fun n ↦ ?_⟩
  rcases le_or_gt N₀ n.natAbs with hn | hn
  · calc ‖c n‖ ≤ M' * r ^ (n.natAbs - N₀) := key _ n (by omega)
      _ = M' * (r ^ N₀)⁻¹ * r ^ n.natAbs := by rw [pow_sub₀ _ hr.ne' hn]; ring
  · calc ‖c n‖ ≤ M' := (hM n).trans (le_max_left _ _)
      _ = M' * (r ^ N₀)⁻¹ * r ^ N₀ := by field_simp
      _ ≤ M' * (r ^ N₀)⁻¹ * r ^ n.natAbs :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 hn.le) (by positivity)

end Decay

section Series

/-- On the closed ball of radius `R`, the terms of `∑ c_n e^{i(ν+2n)z}` are bounded by a summable
sequence when `c` decays faster than every geometric sequence. -/
private lemma exists_summable_bound
    (hc : ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs) (ν : ℂ) (R : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ n z, ‖z‖ ≤ R → ‖c n * cexp (I * (ν + 2 * n) * z)‖ ≤ u n := by
  obtain ⟨C, hC⟩ := hc (Real.exp (-(2 * R)) * 2⁻¹) (by positivity)
  refine ⟨fun n ↦ C * Real.exp (‖ν‖ * R) * 2⁻¹ ^ n.natAbs,
    (summable_pow_natAbs (by norm_num) (by norm_num)).mul_left _, fun n z hz ↦ ?_⟩
  have hexp : ‖cexp (I * (ν + 2 * n) * z)‖ ≤ Real.exp ((‖ν‖ + 2 * n.natAbs) * R) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul]
    exact mul_le_mul (norm_add_two_mul_intCast_le ν n) hz (norm_nonneg _) (by positivity)
  have hcancel : Real.exp (-(2 * R)) ^ n.natAbs * Real.exp (2 * n.natAbs * R) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_zero]
    ring_nf
  rw [norm_mul]
  calc ‖c n‖ * ‖cexp (I * (ν + 2 * n) * z)‖
      ≤ C * (Real.exp (-(2 * R)) * 2⁻¹) ^ n.natAbs * Real.exp ((‖ν‖ + 2 * n.natAbs) * R) :=
        mul_le_mul (hC n) hexp (norm_nonneg _) ((norm_nonneg _).trans (hC n))
    _ = C * Real.exp (‖ν‖ * R) * 2⁻¹ ^ n.natAbs *
        (Real.exp (-(2 * R)) ^ n.natAbs * Real.exp (2 * n.natAbs * R)) := by
      rw [mul_pow, add_mul, Real.exp_add]
      ring
    _ = C * Real.exp (‖ν‖ * R) * 2⁻¹ ^ n.natAbs := by rw [hcancel, mul_one]

private lemma summable_norm_mul_cexp
    (hc : ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs) (ν z : ℂ) :
    Summable fun n ↦ ‖c n * cexp (I * (ν + 2 * n) * z)‖ := by
  obtain ⟨u, hu, hb⟩ := exists_summable_bound hc ν ‖z‖
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hb n z le_rfl

/-- Multiplying the coefficients by `i(ν + 2n)`, as termwise differentiation does, preserves
decay faster than every geometric sequence. -/
private lemma decay_mul_I_mul
    (hc : ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs) (ν : ℂ) :
    ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n * (I * (ν + 2 * n))‖ ≤ C * r ^ n.natAbs := by
  intro r hr
  obtain ⟨C, hC⟩ := hc (r / 2) (by positivity)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C * (‖ν‖ + 2), fun n ↦ ?_⟩
  have h1 : (n.natAbs : ℝ) ≤ 2 ^ n.natAbs := by exact_mod_cast Nat.lt_two_pow_self.le
  have h1' : (1 : ℝ) ≤ 2 ^ n.natAbs := one_le_pow₀ one_le_two
  have h2 : ‖ν‖ + 2 * n.natAbs ≤ (‖ν‖ + 2) * 2 ^ n.natAbs := by nlinarith [norm_nonneg ν]
  rw [norm_mul, norm_mul, norm_I, one_mul]
  calc ‖c n‖ * ‖ν + 2 * n‖ ≤ C * (r / 2) ^ n.natAbs * ((‖ν‖ + 2) * 2 ^ n.natAbs) :=
        mul_le_mul (hC n) ((norm_add_two_mul_intCast_le ν n).trans h2) (norm_nonneg _)
          (by positivity)
    _ = C * (‖ν‖ + 2) * r ^ n.natAbs := by rw [div_pow]; field_simp

private lemma hasDerivAt_mul_cexp (b k z : ℂ) :
    HasDerivAt (fun z ↦ b * cexp (k * z)) (b * k * cexp (k * z)) z := by
  convert ((hasDerivAt_id' z).const_mul k).cexp.const_mul b using 1
  ring

private lemma differentiable_tsum_mul_cexp
    (hc : ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs) (ν : ℂ) :
    Differentiable ℂ fun z ↦ ∑' n, c n * cexp (I * (ν + 2 * n) * z) := by
  intro z
  obtain ⟨u, hu, hb⟩ := exists_summable_bound hc ν (‖z‖ + 1)
  refine (differentiableOn_tsum_of_summable_norm hu
    (fun n y _ ↦ (hasDerivAt_mul_cexp _ _ y).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball fun n y hy ↦ hb n y (mem_ball_zero_iff.1 hy).le).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp))

private lemma deriv_tsum_mul_cexp
    (hc : ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs) (ν : ℂ) :
    deriv (fun z ↦ ∑' n, c n * cexp (I * (ν + 2 * n) * z)) =
      fun z ↦ ∑' n, c n * (I * (ν + 2 * n)) * cexp (I * (ν + 2 * n) * z) := by
  funext z
  obtain ⟨u, hu, hb⟩ := exists_summable_bound hc ν (‖z‖ + 1)
  refine ((hasSum_deriv_of_summable_norm hu
    (fun n y _ ↦ (hasDerivAt_mul_cexp _ _ y).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball (fun n y hy ↦ hb n y (mem_ball_zero_iff.1 hy).le)
    (by simp : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1))).tsum_eq.symm.trans ?_)
  exact tsum_congr fun n ↦ (hasDerivAt_mul_cexp _ _ z).deriv

/-- The terms of the series with exponent `ν + 2(n + 1)` are those with exponent `ν + 2n`
multiplied by `e^{2iz}`. -/
private lemma cexp_add_one (ν z : ℂ) (n : ℤ) :
    cexp (I * (ν + 2 * ↑(n + 1)) * z) = cexp (2 * z * I) * cexp (I * (ν + 2 * n) * z) := by
  rw [← exp_add]
  push_cast
  ring_nf

private lemma cexp_sub_one (ν z : ℂ) (n : ℤ) :
    cexp (I * (ν + 2 * ↑(n - 1)) * z) = cexp (-(2 * z) * I) * cexp (I * (ν + 2 * n) * z) := by
  rw [← exp_add]
  push_cast
  ring_nf

/-- **Floquet solutions from the recurrence.** If `c` is a bounded solution of the recurrence
DLMF 28.2.19, then `z ↦ ∑ c_n e^{i(ν+2n)z}` is an entire solution of Mathieu's equation. -/
theorem IsMathieuRecurrence.isMathieuSolution_tsum (h : IsMathieuRecurrence a q ν c) {M : ℝ}
    (hM : ∀ n, ‖c n‖ ≤ M) :
    IsMathieuSolution a q fun z ↦ ∑' n, c n * cexp (I * (ν + 2 * n) * z) := by
  have hc (r : ℝ) (hr : 0 < r) := h.exists_norm_le_mul_pow hM hr
  have hc' := decay_mul_I_mul hc ν
  refine .mk (differentiable_tsum_mul_cexp hc ν) fun z ↦ ?_
  have hd := deriv_tsum_mul_cexp hc' ν
  rw [deriv_tsum_mul_cexp hc ν, hd]
  set e : ℤ → ℂ := fun n ↦ cexp (I * (ν + 2 * n) * z) with he
  have hB : HasSum (fun n ↦ c n * e n) (∑' n, c n * e n) :=
    (summable_norm_mul_cexp hc ν z).of_norm.hasSum
  have hA : HasSum (fun n ↦ c n * (I * (ν + 2 * n)) * (I * (ν + 2 * n)) * e n)
      (∑' n, c n * (I * (ν + 2 * n)) * (I * (ν + 2 * n)) * e n) :=
    (summable_norm_mul_cexp (decay_mul_I_mul hc' ν) ν z).of_norm.hasSum
  have hP : HasSum (fun n ↦ c (n - 1) * e n) (cexp (2 * z * I) * ∑' n, c n * e n) := by
    refine (Equiv.addRight (1 : ℤ)).hasSum_iff.1 ?_
    convert hB.mul_left (cexp (2 * z * I)) using 1
    funext n
    simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right, he,
      cexp_add_one]
    ring
  have hN : HasSum (fun n ↦ c (n + 1) * e n) (cexp (-(2 * z) * I) * ∑' n, c n * e n) := by
    refine (Equiv.subRight (1 : ℤ)).hasSum_iff.1 ?_
    convert hB.mul_left (cexp (-(2 * z) * I)) using 1
    funext n
    simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel, he, cexp_sub_one]
    ring
  have hall := (hA.add (hB.mul_left a)).sub ((hP.add hN).mul_left q)
  have hzero : (fun n ↦ c n * (I * (ν + 2 * n)) * (I * (ν + 2 * n)) * e n + a * (c n * e n) -
      q * (c (n - 1) * e n + c (n + 1) * e n)) = fun _ ↦ 0 := by
    funext n
    linear_combination e n * h n + c n * (ν + 2 * n) ^ 2 * e n * I_sq
  rw [hzero] at hall
  have h0 := hall.unique hasSum_zero
  simp only [he] at h0
  have hcos := two_cos (2 * z)
  linear_combination h0 - q * (∑' n, c n * cexp (I * (ν + 2 * n) * z)) * hcos

/-- The series `∑ c_n e^{i(ν+2n)z}` is a Floquet solution with exponent `ν`:
shifting `z` by `π` multiplies it by `e^{iπν}`. -/
theorem tsum_mul_cexp_add_pi (c : ℤ → ℂ) (ν z : ℂ) :
    ∑' n, c n * cexp (I * (ν + 2 * n) * (z + π)) =
      cexp (π * I * ν) * ∑' n, c n * cexp (I * (ν + 2 * n) * z) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  calc c n * cexp (I * (ν + 2 * n) * (z + π))
      = c n * cexp (π * I * ν + I * (ν + 2 * n) * z + n * (2 * π * I)) := by
        congr 2
        ring
    _ = cexp (π * I * ν) * (c n * cexp (I * (ν + 2 * n) * z)) := by
        rw [exp_add, exp_add, exp_int_mul_two_pi_mul_I]
        ring

/-- The locally uniform convergence of `∑ c_n e^{i(ν+2n)z}` when `c` decays faster than every
geometric sequence. -/
private lemma tendstoLocallyUniformly_sum_mul_cexp
    (hc : ∀ r : ℝ, 0 < r → ∃ C, ∀ n : ℤ, ‖c n‖ ≤ C * r ^ n.natAbs) (ν : ℂ) :
    TendstoLocallyUniformly (fun (s : Finset ℤ) (z : ℂ) ↦ ∑ n ∈ s, c n * cexp (I * (ν + 2 * n) * z))
      (fun z ↦ ∑' n, c n * cexp (I * (ν + 2 * n) * z)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨u, hu, hb⟩ := exists_summable_bound hc ν R
  exact tendstoUniformlyOn_tsum hu fun n z hz ↦ hb n z (mem_closedBall_zero_iff.1 (hR hz))

end Series

section Coefficients

/-- The Fourier coefficients on `[0, π]` of `x ↦ e^{-iνx} f(x)` as integrals:
the `n`-th one is `π⁻¹ ∫₀^π e^{-i(ν+2n)x} f(x) dx`. -/
private lemma fourierCoeffOn_eq (f : ℝ → ℂ) (ν : ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.pi_pos (fun x : ℝ ↦ cexp (-(I * ν * x)) * f x) n =
      (π : ℂ)⁻¹ * ∫ x in (0 : ℝ)..π, cexp (-(I * (ν + 2 * n) * x)) * f x := by
  rw [AddCircle.fourierCoeffOn_eq_integral, Complex.real_smul, sub_zero]
  congr 1
  · push_cast
    ring
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [AddCircle.fourier_coe_apply, smul_eq_mul]
  rw [← mul_assoc, ← exp_add]
  congr 2
  field_simp
  push_cast
  ring

/-- **The coefficients of the series.** If `∑ ‖c_n‖ < ∞`, the `c_n` are the Fourier coefficients
on `[0, π]` of `x ↦ e^{-iνx} ∑ c_n e^{i(ν+2n)x}`. -/
theorem fourierCoeffOn_tsum_mul_cexp (hc : Summable fun n ↦ ‖c n‖) (ν : ℂ) (m : ℤ) :
    AddCircle.fourierCoeffOn Real.pi_pos
      (fun x : ℝ ↦ cexp (-(I * ν * x)) * ∑' n, c n * cexp (I * (ν + 2 * n) * x)) m = c m := by
  have : Fact (0 < π - 0) := ⟨by simpa using Real.pi_pos⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- The function is the lift of `∑ c_n e^{2inx}` from the circle of length `π`.
  have hf : (fun x : ℝ ↦ cexp (-(I * ν * x)) * ∑' n, c n * cexp (I * (ν + 2 * n) * x)) =
      fun x : ℝ ↦ ∑' n, AddCircle.fourier n (x : AddCircle (π - 0)) • c n := by
    funext x
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, mul_left_comm, ← exp_add, mul_comm]
    congr 2
    push_cast
    field_simp
    ring
  rw [hf, ← congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := π - 0) hc) m,
    AddCircle.fourierCoeffOn_eq_integral,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, add_sub_cancel]

end Coefficients

section Floquet

private lemma exists_bound_fourierCoeffOn {g : ℝ → ℂ} (hg : Continuous g) :
    ∃ M, ∀ n, ‖AddCircle.fourierCoeffOn Real.pi_pos g n‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := π)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨M, norm_fourierCoeffOn_le Real.pi_pos fun x hx ↦ hM x (Ioc_subset_Icc_self hx)⟩

/-- **Green's identity on a period.** For a Floquet solution `w` with exponent `ν` and
`E(x) = e^{-i(ν+2n)x}`, `∫₀^π ((ν + 2n)² - a + 2q cos 2x) E(x) w(x) dx = 0`. -/
private lemma integral_mul_cexp_mul_eq_zero (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (n : ℤ) :
    ∫ x in (0 : ℝ)..π, ((ν + 2 * n) ^ 2 - a + 2 * q * cos (2 * x)) *
      (cexp (-(I * (ν + 2 * n) * x)) * w x) = 0 := by
  have hwc := hw.differentiable.continuous
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ deriv w y * cexp (-(I * (ν + 2 * n) * y)) +
      I * (ν + 2 * n) * (w y * cexp (-(I * (ν + 2 * n) * y))))
      (((ν + 2 * n) ^ 2 - a + 2 * q * cos (2 * x)) * (cexp (-(I * (ν + 2 * n) * x)) * w x)) x := by
    have hE := ((hasDerivAt_id' (x : ℂ)).const_mul (I * (ν + 2 * n))).neg.cexp
    have h := ((hw.hasDerivAt_deriv x).mul hE).add
      (((hw.differentiable x).hasDerivAt.mul hE).const_mul (I * (ν + 2 * n)))
    convert h.comp_ofReal using 1
    linear_combination ((ν + 2 * n) ^ 2 * (cexp (-(I * (ν + 2 * n) * x)) * w x)) * I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hμ : cexp (-(I * (ν + 2 * n) * π)) * cexp (π * I * ν) = 1 := by
    rw [← exp_add, ← exp_int_mul_two_pi_mul_I (-n)]
    push_cast
    ring_nf
  have hw0 : w π = cexp (π * I * ν) * w 0 := by simpa using hper 0
  have hdw : deriv w π = cexp (π * I * ν) * deriv w 0 := by
    have h := congrArg (fun f ↦ deriv f 0) (funext hper)
    simpa [deriv_comp_add_const] using h
  simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one, hw0, hdw]
  linear_combination (deriv w 0 + I * (ν + 2 * n) * w 0) * hμ

/-- **The recurrence for the Fourier coefficients.** For a Floquet solution `w` with exponent `ν`,
the Fourier coefficients on `[0, π]` of `x ↦ e^{-iνx} w(x)` solve the recurrence DLMF 28.2.19. -/
theorem IsMathieuSolution.isMathieuRecurrence_fourierCoeffOn (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) :
    IsMathieuRecurrence a q ν
      (AddCircle.fourierCoeffOn Real.pi_pos fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) := by
  intro n
  have hwc := hw.differentiable.continuous
  have hsplit (x : ℝ) : ((ν + 2 * n) ^ 2 - a + 2 * q * cos (2 * x)) *
      (cexp (-(I * (ν + 2 * n) * x)) * w x) =
      ((ν + 2 * n) ^ 2 - a) * (cexp (-(I * (ν + 2 * n) * x)) * w x) +
        q * (cexp (-(I * (ν + 2 * (n - 1)) * x)) * w x) +
        q * (cexp (-(I * (ν + 2 * (n + 1)) * x)) * w x) := by
    have hcos : 2 * cos (2 * (x : ℂ)) * cexp (-(I * (ν + 2 * n) * x)) =
        cexp (-(I * (ν + 2 * (n - 1)) * x)) + cexp (-(I * (ν + 2 * (n + 1)) * x)) := by
      rw [two_cos, add_mul, ← exp_add, ← exp_add]
      congr 1 <;> congr 1 <;> ring
    linear_combination (q * w x) * hcos
  have hG := integral_mul_cexp_mul_eq_zero hw hper n
  rw [intervalIntegral.integral_congr fun x _ ↦ hsplit x,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hG
  simp only [fourierCoeffOn_eq]
  push_cast
  linear_combination (-(π : ℂ)⁻¹) * hG

/-- **Decay of the Fourier coefficients of a Floquet solution.** For a Floquet solution `w` with
exponent `ν`, the Fourier coefficients on `[0, π]` of `x ↦ e^{-iνx} w(x)` decay faster than every
geometric sequence. -/
theorem IsMathieuSolution.exists_norm_fourierCoeffOn_le (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) {r : ℝ} (hr : 0 < r) :
    ∃ C, ∀ n : ℤ, ‖AddCircle.fourierCoeffOn Real.pi_pos
      (fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) n‖ ≤ C * r ^ n.natAbs := by
  have hwc := hw.differentiable.continuous
  obtain ⟨M, hM⟩ := exists_bound_fourierCoeffOn
    (g := fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) (by fun_prop)
  exact (hw.isMathieuRecurrence_fourierCoeffOn hper).exists_norm_le_mul_pow hM hr

/-- **Summability of the Fourier coefficients** (DLMF 28.2.20). For a Floquet solution `w` with
exponent `ν`, the Fourier coefficients on `[0, π]` of `x ↦ e^{-iνx} w(x)` are absolutely
summable. -/
theorem IsMathieuSolution.summable_norm_fourierCoeffOn (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) :
    Summable fun n : ℤ ↦ ‖AddCircle.fourierCoeffOn Real.pi_pos
      (fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) n‖ := by
  obtain ⟨C, hC⟩ := hw.exists_norm_fourierCoeffOn_le hper (r := 1 / 2) (by norm_num)
  exact ((summable_pow_natAbs (by norm_num) (by norm_num)).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hC

/-- A Floquet solution is the sum of its Fourier series on all of `ℂ`. -/
private lemma IsMathieuSolution.tsum_fourierCoeffOn_mul_cexp (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) :
    (fun z ↦ ∑' n, AddCircle.fourierCoeffOn Real.pi_pos
      (fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) n * cexp (I * (ν + 2 * n) * z)) = w := by
  have hwc := hw.differentiable.continuous
  set c := AddCircle.fourierCoeffOn Real.pi_pos fun x : ℝ ↦ cexp (-(I * ν * x)) * w x
  obtain ⟨M, hM⟩ := exists_bound_fourierCoeffOn
    (g := fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) (by fun_prop)
  have hS := (hw.isMathieuRecurrence_fourierCoeffOn hper).isMathieuSolution_tsum hM
  have hsum : Summable fun n ↦ ‖c n‖ := hw.summable_norm_fourierCoeffOn hper
  have hSc := hS.differentiable.continuous
  have heq := eqOn_Icc_of_fourierCoeffOn_eq Real.pi_pos
    (f := fun x : ℝ ↦ cexp (-(I * ν * x)) * ∑' n, c n * cexp (I * (ν + 2 * n) * x))
    (g := fun x : ℝ ↦ cexp (-(I * ν * x)) * w x)
    (Continuous.continuousOn (Continuous.mul (by fun_prop) (hSc.comp continuous_ofReal)))
    (by fun_prop)
    (fourierCoeffOn_tsum_mul_cexp hsum ν)
  have hSw (x : ℝ) (hx : x ∈ Icc 0 π) : ∑' n, c n * cexp (I * (ν + 2 * n) * x) = w x :=
    mul_left_cancel₀ (exp_ne_zero _) (heq hx)
  have hmem : Icc (0 : ℝ) π ∈ 𝓝 (π / 2) :=
    Icc_mem_nhds (by positivity) (by linarith [Real.pi_pos])
  refine hS.eq_of_eq_of_deriv_eq (z₀ := ((π / 2 : ℝ) : ℂ)) hw
    (hSw _ ⟨by positivity, by linarith [Real.pi_pos]⟩) ?_
  exact ((hS.differentiable _).hasDerivAt.comp_ofReal (z := π / 2)).unique
    (((hw.differentiable _).hasDerivAt.comp_ofReal (z := π / 2)).congr_of_eventuallyEq
      (eventually_of_mem hmem hSw))

/-- **Fourier series of a Floquet solution** (DLMF 28.2.18–28.2.19). A Floquet solution `w` with
exponent `ν` is the sum `w(z) = ∑ c_n e^{i(ν+2n)z}` for every `z ∈ ℂ`, where the `c_n` are the
Fourier coefficients on `[0, π]` of `x ↦ e^{-iνx} w(x)`. -/
theorem IsMathieuSolution.hasSum_fourierCoeffOn_mul_cexp (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (z : ℂ) :
    HasSum (fun n : ℤ ↦ AddCircle.fourierCoeffOn Real.pi_pos
      (fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) n * cexp (I * (ν + 2 * n) * z)) (w z) := by
  have hs := summable_norm_mul_cexp (fun r hr ↦ hw.exists_norm_fourierCoeffOn_le hper hr) ν z
  have h := hs.of_norm.hasSum
  rwa [congrFun (hw.tsum_fourierCoeffOn_mul_cexp hper) z] at h

/-- The Fourier series of a Floquet solution converges absolutely at every `z ∈ ℂ`. -/
theorem IsMathieuSolution.summable_norm_fourierCoeffOn_mul_cexp (hw : IsMathieuSolution a q w)
    (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) (z : ℂ) :
    Summable fun n : ℤ ↦ ‖AddCircle.fourierCoeffOn Real.pi_pos
      (fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) n * cexp (I * (ν + 2 * n) * z)‖ :=
  summable_norm_mul_cexp (fun _ hr ↦ hw.exists_norm_fourierCoeffOn_le hper hr) ν z

/-- The Fourier series of a Floquet solution converges to it locally uniformly on `ℂ`. -/
theorem IsMathieuSolution.tendstoLocallyUniformly_fourierCoeffOn_mul_cexp
    (hw : IsMathieuSolution a q w) (hper : ∀ z, w (z + π) = cexp (π * I * ν) * w z) :
    TendstoLocallyUniformly (fun (s : Finset ℤ) (z : ℂ) ↦ ∑ n ∈ s,
      AddCircle.fourierCoeffOn Real.pi_pos (fun x : ℝ ↦ cexp (-(I * ν * x)) * w x) n *
        cexp (I * (ν + 2 * n) * z)) w atTop := by
  have h := tendstoLocallyUniformly_sum_mul_cexp
    (fun _ hr ↦ hw.exists_norm_fourierCoeffOn_le hper hr) ν
  rwa [hw.tsum_fourierCoeffOn_mul_cexp hper] at h

/-- **Floquet solutions and the recurrence** (DLMF 28.2.19–28.2.20). Mathieu's equation has a
nontrivial solution with `w(z + π) = e^{iπν} w(z)` if and only if the recurrence
`(a - (ν + 2n)²) c_n - q (c_{n-1} + c_{n+1}) = 0` has a nontrivial solution with
`∑ ‖c_n‖ < ∞`. -/
theorem exists_mathieuFloquet_iff_exists_isMathieuRecurrence (a q ν : ℂ) :
    (∃ w, IsMathieuSolution a q w ∧ w ≠ 0 ∧ ∀ z, w (z + π) = cexp (π * I * ν) * w z) ↔
      ∃ c : ℤ → ℂ, IsMathieuRecurrence a q ν c ∧ c ≠ 0 ∧ Summable fun n ↦ ‖c n‖ := by
  constructor
  · rintro ⟨w, hw, hw0, hper⟩
    refine ⟨_, hw.isMathieuRecurrence_fourierCoeffOn hper, fun hc ↦ hw0 ?_,
      hw.summable_norm_fourierCoeffOn hper⟩
    rw [← hw.tsum_fourierCoeffOn_mul_cexp hper, hc]
    funext z
    simp
  · rintro ⟨c, hrec, hc0, hsum⟩
    have hS := hrec.isMathieuSolution_tsum fun n ↦ hsum.le_tsum n fun _ _ ↦ norm_nonneg _
    refine ⟨_, hS, fun h0 ↦ hc0 ?_, fun z ↦ tsum_mul_cexp_add_pi c ν z⟩
    have h0' (z : ℂ) : ∑' n, c n * cexp (I * (ν + 2 * n) * z) = 0 := congrFun h0 z
    funext m
    rw [← fourierCoeffOn_tsum_mul_cexp hsum ν m, fourierCoeffOn_eq]
    simp [h0']

end Floquet

end TauCeti
