/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.ZetaValues
public import TauCeti.Combinatorics.Enumerative.Zigzag
public import TauCeti.NumberTheory.EulerPolynomials.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Leibniz
import TauCeti.NumberTheory.EulerPolynomials.Bernoulli
import TauCeti.NumberTheory.EulerPolynomials.EulerNumbers
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fourier series of the Euler polynomials and Dirichlet beta values

For `n ≥ 1` and `0 ≤ x ≤ 1` the Euler polynomials have the Fourier series
`∑_{k ≥ 0} sin((2k+1)πx)/(2k+1)^{2n+1} = (-1)ⁿ π^{2n+1}/(4 (2n)!) E_{2n}(x)` and
`∑_{k ≥ 0} cos((2k+1)πx)/(2k+1)^{2n} = (-1)ⁿ π^{2n}/(4 (2n-1)!) E_{2n-1}(x)`.
They follow from the Fourier series of the Bernoulli polynomials on `[0, 1]`
(`hasSum_one_div_nat_pow_mul_sin`, `hasSum_one_div_nat_pow_mul_cos`) and the expression
`Eₙ(x) = 2^{n+1}/(n+1) (B_{n+1}((x+1)/2) - B_{n+1}(x/2))`
(`Polynomial.aeval_euler_eq_bernoulli`): in the difference of the two Bernoulli series the shift
of the argument by a half period multiplies the `m`-th term by `(-1)ᵐ`, so the even terms cancel
and the odd terms double (`TauCeti.hasSum_odd_of_hasSum_neg_one_pow_sub_one_smul`).

At `x = 1/2`, where `sin((2k+1)π/2) = (-1)ᵏ` and `E_{2n}(1/2) = 𝐄_{2n}/2^{2n}`
(`TauCeti.eulerNumber_eq_two_pow_mul_euler_eval`), the sine series gives the values `β(2n+1)` of
the Dirichlet beta function `β(s) = ∑_{k ≥ 0} (-1)ᵏ/(2k+1)ˢ` through the signed Euler numbers
`𝐄_{2n}`:
`∑_{k ≥ 0} (-1)ᵏ/(2k+1)^{2n+1} = (-1)ⁿ 𝐄_{2n} π^{2n+1}/(4^{n+1} (2n)!)`. For `n ≥ 1` the series
converges absolutely; for `n = 0` it is Leibniz's series for `π/4`, and its partial sums still
converge to the same expression. At `x = 0` the cosine series gives the sums of the reciprocal
even powers of the odd integers through the values `E_{2n-1}(0)`.

Since these beta values tend to `1`, the signed Euler numbers grow like
`(-1)ⁿ 𝐄_{2n} ∼ 2^{2n+2} (2n)!/π^{2n+1}`.

## Main statements

* `TauCeti.hasSum_sin_div_odd_pow_eq_euler`: the sine series of `E_{2n}` (DLMF 24.8.4).
* `TauCeti.hasSum_cos_div_odd_pow_eq_euler`: the cosine series of `E_{2n-1}` (DLMF 24.8.5).
* `TauCeti.hasSum_one_div_odd_pow_eq_euler_eval_zero`:
  `∑_{k ≥ 0} 1/(2k+1)^{2n} = (-1)ⁿ π^{2n} E_{2n-1}(0)/(4 (2n-1)!)`.
* `TauCeti.hasSum_neg_one_pow_div_odd_pow_eq_eulerNumber`: the Dirichlet beta values
  `β(2n+1)` for `n ≥ 1`.
* `TauCeti.tendsto_sum_neg_one_pow_div_odd_pow_eq_eulerNumber`: the partial sums of the same
  series converge to the same value for every `n ≥ 0`.
* `TauCeti.tendsto_tsum_neg_one_pow_div_odd_pow_nhds_one`: `β(2n+1) → 1` as `n → ∞`.
* `TauCeti.isEquivalent_eulerNumber_two_mul`: `(-1)ⁿ 𝐄_{2n} ∼ 2^{2n+2} (2n)!/π^{2n+1}`
  (DLMF 24.11.3).

## References

* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.8.4 and 24.8.5, p. 592, and 24.11.3, p. 593.
* L. Comtet, *Advanced Combinatorics*, D. Reidel, 1974, Chapter 1, Exercise 37, p. 89.
* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), `COMB/Euler/DirichletBeta.lean`:
  an earlier formalization of the Dirichlet beta values, `hasSum_dirichletBeta_two_mul_add_one`
  and `tendsto_sum_range_dirichletBeta_two_mul_add_one`, the same pair of a `HasSum` statement for
  `n ≥ 1` and a partial-sum statement for every `n` as
  `hasSum_neg_one_pow_div_odd_pow_eq_eulerNumber` and
  `tendsto_sum_neg_one_pow_div_odd_pow_eq_eulerNumber` here.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
  `DLMF/BernoulliEuler/Series.lean` and `DLMF/BernoulliEuler/Asymptotics.lean`: earlier
  formalizations of DLMF 24.8.4–24.8.5 (`hasSum_sin_odd_eulerFun`, `hasSum_cos_odd_eulerFun`) and
  24.11.3 (`eulerNumber_two_mul_isEquivalent`). The statements here follow the forms of these
  results in the Tau Ceti roadmap, and the proofs go through the Bernoulli Fourier series of Mathlib
  as described above.
-/

public section

open Asymptotics Filter Finset Polynomial Real Topology
open scoped Nat

namespace TauCeti

/-- **Fourier series of the Euler polynomials of even index** (DLMF 24.8.4): for `n ≥ 1` and
`0 ≤ x ≤ 1`, `∑_{k ≥ 0} sin((2k+1)πx)/(2k+1)^{2n+1} = (-1)ⁿ π^{2n+1}/(4 (2n)!) E_{2n}(x)`. -/
theorem hasSum_sin_div_odd_pow_eq_euler {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ Real.sin ((2 * k + 1) * π * x) / (2 * k + 1) ^ (2 * n + 1))
      ((-1) ^ n * π ^ (2 * n + 1) / (4 * (2 * n)!) * aeval x (euler (2 * n))) := by
  -- The Bernoulli sine series at `(x + 1)/2` and `x/2`, both in `[0, 1]`.
  have h1 := hasSum_one_div_nat_pow_mul_sin hn
    (x := (x + 1) / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 := hasSum_one_div_nat_pow_mul_sin hn
    (x := x / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h := hasSum_odd_of_hasSum_neg_one_pow_sub_one_smul (R := ℝ)
    (a := fun m : ℕ ↦ Real.sin (m * π * x) / (m : ℝ) ^ (2 * n + 1)) (h1.sub h2 |>.congr_fun ?_)
  · convert h using 1
    · ext k
      push_cast
      ring
    · rw [aeval_euler_eq_bernoulli, Nat.factorial_succ]
      simp only [eval_map_algebraMap, invOf_eq_inv, smul_eq_mul]
      push_cast
      field_simp
      ring
  · -- Shifting the argument by half a period multiplies the `m`-th term by `(-1)ᵐ`.
    intro m
    have hs : 2 * π * m * ((x + 1) / 2) = m * π * x + m * π := by ring
    have hs' : 2 * π * m * (x / 2) = m * π * x := by ring
    simp only [hs, hs', Real.sin_add_nat_mul_pi, smul_eq_mul]
    ring

/-- **Fourier series of the Euler polynomials of odd index** (DLMF 24.8.5): for `n ≥ 1` and
`0 ≤ x ≤ 1`, `∑_{k ≥ 0} cos((2k+1)πx)/(2k+1)^{2n} = (-1)ⁿ π^{2n}/(4 (2n-1)!) E_{2n-1}(x)`. -/
theorem hasSum_cos_div_odd_pow_eq_euler {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ Real.cos ((2 * k + 1) * π * x) / (2 * k + 1) ^ (2 * n))
      ((-1) ^ n * π ^ (2 * n) / (4 * (2 * n - 1)!) * aeval x (euler (2 * n - 1))) := by
  -- The Bernoulli cosine series at `(x + 1)/2` and `x/2`, both in `[0, 1]`.
  have h1 := hasSum_one_div_nat_pow_mul_cos hn
    (x := (x + 1) / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 := hasSum_one_div_nat_pow_mul_cos hn
    (x := x / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h := hasSum_odd_of_hasSum_neg_one_pow_sub_one_smul (R := ℝ)
    (a := fun m : ℕ ↦ Real.cos (m * π * x) / (m : ℝ) ^ (2 * n)) (h1.sub h2 |>.congr_fun ?_)
  · convert h using 1
    · ext k
      push_cast
      ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
      have hm : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hm, aeval_euler_eq_bernoulli, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.factorial_succ (2 * m + 1)]
      simp only [eval_map_algebraMap, invOf_eq_inv, smul_eq_mul]
      push_cast
      field_simp
      ring
  · -- Shifting the argument by half a period multiplies the `m`-th term by `(-1)ᵐ`.
    intro m
    have hs : 2 * π * m * ((x + 1) / 2) = m * π * x + m * π := by ring
    have hs' : 2 * π * m * (x / 2) = m * π * x := by ring
    simp only [hs, hs', Real.cos_add_nat_mul_pi, smul_eq_mul]
    ring

/-- **Sums of reciprocal even powers of the odd integers**: for `n ≥ 1`,
`∑_{k ≥ 0} 1/(2k+1)^{2n} = (-1)ⁿ π^{2n} E_{2n-1}(0)/(4 (2n-1)!)`. -/
theorem hasSum_one_div_odd_pow_eq_euler_eval_zero {n : ℕ} (hn : n ≠ 0) :
    HasSum (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ (2 * n))
      ((-1) ^ n * π ^ (2 * n) * (euler (2 * n - 1)).eval 0 / (4 * (2 * n - 1)!)) := by
  convert hasSum_cos_div_odd_pow_eq_euler hn (x := 0) ⟨le_rfl, zero_le_one⟩ using 1
  · simp
  · rw [← map_zero (algebraMap ℚ ℝ), aeval_algebraMap_apply_eq_algebraMap_eval]
    simp only [eq_ratCast]
    ring

/-- **Dirichlet beta values at odd integers** (Comtet, Chapter 1, Exercise 37; DLMF 24.8.4 at
`x = 1/2`): for `n ≥ 1`, the absolutely convergent series `∑_{k ≥ 0} (-1)ᵏ/(2k+1)^{2n+1}` has
the sum `(-1)ⁿ 𝐄_{2n} π^{2n+1}/(4^{n+1} (2n)!)`. -/
theorem hasSum_neg_one_pow_div_odd_pow_eq_eulerNumber {n : ℕ} (hn : n ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * k + 1) ^ (2 * n + 1))
      ((-1) ^ n * eulerNumber (2 * n) * π ^ (2 * n + 1) / (4 ^ (n + 1) * (2 * n)!)) := by
  convert hasSum_sin_div_odd_pow_eq_euler hn (x := 2⁻¹) ⟨by norm_num, by norm_num⟩ using 1
  · -- `sin((2k+1)π/2) = (-1)ᵏ`.
    ext k
    rw [show (2 * k + 1) * π * 2⁻¹ = π / 2 + k * π by ring, Real.sin_add_nat_mul_pi,
      Real.sin_pi_div_two, mul_one]
  · -- `E_{2n}(1/2) = 𝐄_{2n}/2^{2n}`.
    have he : aeval (2⁻¹ : ℝ) (euler (2 * n)) = eulerNumber (2 * n) / 2 ^ (2 * n) := by
      have h := congrArg (Rat.cast (K := ℝ)) (eulerNumber_eq_two_pow_mul_euler_eval (2 * n))
      rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h
      rw [show (2⁻¹ : ℝ) = algebraMap ℚ ℝ 2⁻¹ by simp,
        aeval_algebraMap_apply_eq_algebraMap_eval, eq_ratCast, h]
      field_simp
    rw [he, pow_succ 4, pow_mul]
    field_simp
    ring

/-- **Partial sums of the Dirichlet beta series at odd integers**: for every `n ≥ 0` the partial
sums of `∑_{k ≥ 0} (-1)ᵏ/(2k+1)^{2n+1}` converge to `(-1)ⁿ 𝐄_{2n} π^{2n+1}/(4^{n+1} (2n)!)`.
At `n = 0` this is Leibniz's series for `π/4`, which converges only conditionally. -/
theorem tendsto_sum_neg_one_pow_div_odd_pow_eq_eulerNumber (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (-1 : ℝ) ^ k / (2 * k + 1) ^ (2 * n + 1)) atTop
      (𝓝 ((-1) ^ n * eulerNumber (2 * n) * π ^ (2 * n + 1) / (4 ^ (n + 1) * (2 * n)!))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using Real.tendsto_sum_pi_div_four
  · exact (hasSum_neg_one_pow_div_odd_pow_eq_eulerNumber hn).tendsto_sum_nat

/-- The Dirichlet beta values at odd integers tend to `1`:
`∑_{k ≥ 0} (-1)ᵏ/(2k+1)^{2n+1} → 1` as `n → ∞`. -/
theorem tendsto_tsum_neg_one_pow_div_odd_pow_nhds_one :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ (2 * n + 1)) atTop (𝓝 1) := by
  -- Dominated convergence, with the termwise limit `1, 0, 0, …` and the bound `1/(2k+1)³`.
  have hlim : ∑' k : ℕ, (if k = 0 then 1 else 0 : ℝ) = 1 := tsum_ite_eq 0 1
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (n k : ℕ) ↦ (-1 : ℝ) ^ k / (2 * k + 1) ^ (2 * n + 1))
    (g := fun k : ℕ ↦ if k = 0 then 1 else 0) (bound := fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ 3)
    ?_ (fun k ↦ ?_) ?_
  · rwa [hlim] at h
  · refine ((summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))).of_nonneg_of_le
      (fun k ↦ by positivity) fun k ↦ ?_
    push_cast
    gcongr
    linarith
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · -- For `k ≥ 1`, `(-1)ᵏ/(2k+1)^{2n+1} = (-1)ᵏ (1/(2k+1))^{2n+1} → 0`.
      have hr : (1 / (2 * k + 1 : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hk)
        linarith
      have h2n : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
        tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩
      have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp h2n).const_mul
        ((-1 : ℝ) ^ k)
      rw [mul_zero] at h0
      simpa only [hk, ↓reduceIte, Function.comp_def, div_pow, one_pow, mul_one_div] using h0
  · filter_upwards [eventually_ne_atTop 0] with n hn k
    simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    gcongr
    · linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    · omega

/-- **Growth of the signed Euler numbers** (DLMF 24.11.3):
`(-1)ⁿ 𝐄_{2n} ∼ 2^{2n+2} (2n)!/π^{2n+1}`. -/
theorem isEquivalent_eulerNumber_two_mul :
    (fun n : ℕ ↦ (-1 : ℝ) ^ n * eulerNumber (2 * n)) ~[atTop]
      fun n ↦ 2 ^ (2 * n + 2) * ((2 * n)! : ℝ) / π ^ (2 * n + 1) := by
  -- The ratio of the two sides is the Dirichlet beta value `β(2n+1)`, which tends to `1`.
  refine isEquivalent_of_tendsto_one (tendsto_tsum_neg_one_pow_div_odd_pow_nhds_one.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h4 : (4 : ℝ) ^ (n + 1) = 2 ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]
    norm_num
  rw [(hasSum_neg_one_pow_div_odd_pow_eq_eulerNumber hn).tsum_eq, Pi.div_apply, h4]
  field_simp

end TauCeti
