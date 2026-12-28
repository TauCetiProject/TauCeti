/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Log.NearZero
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Complementary
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# Series and the value at the origin of the generalized exponential integral

This file proves the series of the generalized exponential integral
`E_p(z) = z^{p−1} Γ(1 − p, z)` (`TauCeti.expIntegralE`) about the origin, its closed forms at
the positive integral orders, the corresponding formulas for `Γ(−n, z)`, and its limit at the
origin. Throughout, `z` ranges over `slitPlane`, where `E_p` is the principal branch.

## Main results

* `TauCeti.tricomiIncompleteGamma_one_sub`: `γ*(1 − p, z) = z^{p−1} − E_p(z)/Γ(1 − p)` for every
  `p`, and `TauCeti.hasSum_cpow_sub_expIntegralE_div_Gamma`, its series form DLMF 8.19.11;
* `TauCeti.hasSum_cpow_mul_Gamma_sub_expIntegralE`: DLMF 8.19.10,
  `E_p(z) = z^{p−1} Γ(1 − p) − ∑ (−z)ᵏ/(k! (1 − p + k))` for `p ∉ ℤ_{>0}`;
* `TauCeti.hasSum_mul_digamma_sub_log_sub_expIntegralE`: DLMF 8.19.8,
  `E_{n+1}(z) = ((−z)ⁿ/n!) (ψ(n + 1) − ln z) − ∑_{k ≠ n} (−z)ᵏ/(k! (k − n))`;
* `TauCeti.expIntegralE_natCast_add_one`: DLMF 8.19.7, `E_{n+1}` in terms of `E₁`;
* `TauCeti.hasSum_pow_div_factorial_mul_digamma`: DLMF 6.6.3,
  `∑ ψ(k + 1) zᵏ/k! = e^z (E₁(z) + ln z)`, and
  `TauCeti.expIntegralE_natCast_add_one_eq_tsum_digamma`, DLMF 8.19.9;
* `TauCeti.upperIncompleteGamma_neg_natCast` and
  `TauCeti.hasSum_mul_upperIncompleteGamma_neg_natCast`: the two forms of DLMF 8.4.15 for
  `Γ(−n, z)`;
* `TauCeti.tendsto_mul_expIntegralE_zero`: `z E_q(z) → 0` as `z → 0` for `Re q > 0`;
* `TauCeti.tendsto_expIntegralE_zero` and `TauCeti.continuousOn_update_expIntegralE_zero`:
  DLMF 8.19.6, `E_p(z) → 1/(p − 1)` as `z → 0` for `Re p > 1`, so that the extension of `E_p` by
  `E_p(0) = 1/(p − 1)` is continuous on `slitPlane ∪ {0}`;
* `TauCeti.update_expIntegralE_zero_eq_integral`: for `Re p > 1`, that extension is
  `∫₁^∞ e^{−zt} t^{−p} dt` on the closed half-plane `Re z ≥ 0`.

The remaining special values of the section, DLMF 8.19.5 (`E₀(z) = e^{−z}/z`), 8.4.4
(`Γ(0, z) = E₁(z)`) and 8.4.13 (`Γ(1 − n, z) = z^{1−n} E_n(z)`), are
`TauCeti.expIntegralE_zero_left`, `TauCeti.expIntegralE_one_left` and
`TauCeti.cpow_one_sub_mul_expIntegralE`.

The series at the positive integers are obtained from DLMF 8.19.10 as `p → 1`: the pole of
`Γ(1 − p)` cancels the term `k = 0` and leaves the derivative `−ln z − γ` of
`ε ↦ z^{−ε} Γ(1 + ε)` at `0` (`Complex.hasDerivAt_Gamma_one`), which gives `E₁`; the higher
orders follow by the recurrence DLMF 8.19.12 (`TauCeti.expIntegralE_add_one`).

## References

* NIST *Digital Library of Mathematical Functions*, §§8.4 and 8.19, <https://dlmf.nist.gov/8.19>,
  and §6.6.
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Ch. 2, Ex. 3.5, p. 43.
* A. Cuyt, V. B. Petersen, B. Verdonk, H. Waadeland and W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, (14.1.11), p. 276.

The induction for DLMF 8.19.8 and 8.4.15, the Cauchy product for DLMF 6.6.3 and the reflection for
8.4.15 are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/IncompleteGamma/ExponentialIntegral/RepresentationsAndContinuation.lean`
(`expIntegralE_nat_finite`, `expIntegralE_nat_hasSum`, `expIntE1_digamma_series`,
`GeneralizedExpIntegral.digamma_conv_term`, `expIntegralE_hasSum_noninteger`,
`expIntegralE_hasSum_exponential`) and `DLMF/IncompleteGamma/SpecialValues.lean`
(`upperIncompleteGamma_neg_nat_finite`, `upperIncompleteGamma_neg_nat_hasSum`).
-/

public section

noncomputable section

open Complex Filter Finset Set
open scoped Nat Real Topology

namespace TauCeti

/-! ### The series for non-integral order -/

/-- Tricomi's function at `1 − p` in terms of the generalized exponential integral:
`γ*(1 − p, z) = z^{p−1} − E_p(z)/Γ(1 − p)` for every `p` and every `z ∈ slitPlane`. At the
positive integers `p = n + 1`, where `Γ(1 − p)` has a pole, Lean's `Gamma` vanishes and the
identity reads `γ*(−n, z) = zⁿ` (DLMF 8.4.12). -/
theorem tricomiIncompleteGamma_one_sub (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    tricomiIncompleteGamma (1 - p) z = z ^ (p - 1) - expIntegralE p z / Gamma (1 - p) := by
  by_cases ha : ∀ n : ℕ, 1 - p ≠ -n
  · have hΓ : Gamma (1 - p) ≠ 0 := Gamma_ne_zero ha
    have hz0 := slitPlane_ne_zero hz
    have hpow : z ^ (p - 1) * z ^ (1 - p) = 1 := by
      rw [← cpow_add _ _ hz0, sub_add_sub_cancel', sub_self, cpow_zero]
    have h := upperIncompleteGamma_add_lowerIncompleteGamma ha hz
    rw [lowerIncompleteGamma_def, regularizedGamma_def] at h
    rw [expIntegralE_def]
    field_simp
    linear_combination z ^ (p - 1) * h - Gamma (1 - p) * tricomiIncompleteGamma (1 - p) z * hpow
  · push Not at ha
    obtain ⟨n, hn⟩ := ha
    have hp : p - 1 = n := by linear_combination -hn
    rw [hn, tricomiIncompleteGamma_neg_natCast, Gamma_neg_nat_eq_zero, div_zero, sub_zero, hp,
      cpow_natCast]

/-- **DLMF 8.19.11**: `e^{−z} ∑ zᵏ/Γ(2 − p + k) = z^{p−1} − E_p(z)/Γ(1 − p)` for every `p` and
every `z ∈ slitPlane`. For `p ∉ ℤ_{>0}` this is DLMF's
`E_p(z) = Γ(1 − p) (z^{p−1} − e^{−z} ∑ zᵏ/Γ(2 − p + k))`; at the positive integers `p = n + 1`,
where Lean's `Γ(1 − p)` is `0`, the right side is `zⁿ`. -/
theorem hasSum_cpow_sub_expIntegralE_div_Gamma (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => cexp (-z) * z ^ k / Gamma (2 - p + k))
      (z ^ (p - 1) - expIntegralE p z / Gamma (1 - p)) := by
  rw [← tricomiIncompleteGamma_one_sub p hz]
  refine (hasSum_tricomiIncompleteGamma (1 - p) z).congr_fun fun k => ?_
  congr 2
  ring

/-- **DLMF 8.19.10**: for `p ∉ ℤ_{>0}` and `z ∈ slitPlane`,
`E_p(z) = z^{p−1} Γ(1 − p) − ∑ (−z)ᵏ/(k! (1 − p + k))`. -/
theorem hasSum_cpow_mul_Gamma_sub_expIntegralE {p : ℂ} (hp : ∀ n : ℕ, p ≠ n + 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => (-z) ^ k / (k ! * (1 - p + k)))
      (z ^ (p - 1) * Gamma (1 - p) - expIntegralE p z) := by
  have ha (n : ℕ) : 1 - p ≠ -n := fun h => hp n (by linear_combination -h)
  have hΓ : Gamma (1 - p) ≠ 0 := Gamma_ne_zero ha
  have h := (hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha z).mul_left (Gamma (1 - p))
  rw [tricomiIncompleteGamma_one_sub p hz, mul_sub, mul_div_cancel₀ _ hΓ, mul_comm] at h
  exact h.congr_fun fun k => by rw [← mul_assoc, mul_inv_cancel₀ hΓ, one_mul]

/-! ### The series for positive integral order -/

/-- The terms `(−z)^{k+1}/((k + 1)! (ε + k + 1))` are bounded by `2 ‖z‖^{k+1}/(k + 1)!` for
`‖ε‖ ≤ 1/2`. -/
private theorem norm_pow_succ_div_le {z ε : ℂ} (hε : ‖ε‖ ≤ 1 / 2) (k : ℕ) :
    ‖(-z) ^ (k + 1) / ((k + 1)! * (ε + (k + 1)))‖ ≤ 2 * (‖z‖ ^ (k + 1) / (k + 1)!) := by
  have hk : (1 / 2 : ℝ) ≤ ‖ε + (k + 1)‖ := by
    have h := norm_sub_le (ε + (k + 1)) ε
    rw [add_sub_cancel_left, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast] at h
    push_cast at h
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc ‖z‖ ^ (k + 1) = 2 * (‖z‖ ^ (k + 1) / (k + 1)!) * ((k + 1)! * (1 / 2)) := by
        field_simp
    _ ≤ 2 * (‖z‖ ^ (k + 1) / (k + 1)!) * ((k + 1)! * ‖ε + (k + 1)‖) := by gcongr

/-- `‖ε‖ ≤ 1/2` eventually in the punctured neighbourhood of `0`. -/
private theorem eventually_norm_le_half : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ ≤ 1 / 2 := by
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  simpa using hε

/-- The series `∑ (−z)^{k+1}/((k + 1)! (ε + k + 1))` is continuous at `ε = 0`, by dominated
convergence. -/
private theorem tendsto_tsum_pow_succ_div (z : ℂ) :
    Tendsto (fun ε : ℂ => ∑' k : ℕ, (-z) ^ (k + 1) / ((k + 1)! * (ε + (k + 1)))) (𝓝[≠] 0)
      (𝓝 (∑' k : ℕ, (-z) ^ (k + 1) / ((k + 1)! * (0 + (k + 1))))) := by
  refine tendsto_tsum_of_dominated_convergence
    (((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial ‖z‖)).mul_left 2) (fun k => ?_)
    (eventually_norm_le_half.mono fun ε hε k => norm_pow_succ_div_le hε k)
  have hk : ((k + 1)! : ℂ) * (0 + (k + 1)) ≠ 0 := by
    rw [zero_add]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
      (by exact_mod_cast Nat.succ_ne_zero k)
  exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.add
    continuousAt_const)) hk).tendsto.mono_left nhdsWithin_le_nhds

/-- DLMF 8.19.10 at `p = 1 − ε`, `ε ∉ −ℕ`, with its term `k = 0` split off:
`∑ (−z)^{k+1}/((k + 1)! (ε + k + 1)) = ε⁻¹ (z^{−ε} Γ(ε + 1) − 1) − E_{1−ε}(z)`. -/
private theorem tsum_pow_succ_div_eq {z ε : ℂ} (hz : z ∈ slitPlane) (hε : ∀ n : ℕ, ε ≠ -n) :
    ∑' k : ℕ, (-z) ^ (k + 1) / ((k + 1)! * (ε + (k + 1))) =
      ε⁻¹ * (z ^ (-ε) * Gamma (ε + 1) - 1) - expIntegralE (1 - ε) z := by
  have hε0 : ε ≠ 0 := by simpa using hε 0
  have hp (n : ℕ) : 1 - ε ≠ n + 1 := fun h => hε n (by linear_combination -h)
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_cpow_mul_Gamma_sub_expIntegralE hp hz)
  rw [(h.congr_fun fun k => ?_).tsum_eq]
  · simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, Nat.cast_zero, one_mul, add_zero, sub_sub_cancel, Gamma_add_one ε hε0]
    rw [show 1 - ε - 1 = -ε by ring]
    field_simp
    ring
  · push_cast
    ring

/-- `E₁(z) = −γ − ln z − ∑_{k ≥ 1} (−z)ᵏ/(k · k!)` on `slitPlane` (DLMF 8.19.8 at `n = 1`),
as the limit `p → 1` of DLMF 8.19.10: the pole of `Γ(1 − p)` cancels the term `k = 0` of the
series, leaving the derivative `−ln z − γ` of `ε ↦ z^{−ε} Γ(1 + ε)` at `0`. -/
private theorem hasSum_neg_eulerMascheroniConstant_sub_log_sub_expIntegralE_one {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => (-z) ^ (k + 1) / ((k + 1)! * (k + 1)))
      (-Real.eulerMascheroniConstant - log z - expIntegralE 1 z) := by
  -- `ε ↦ z^{−ε} Γ(ε + 1)` has derivative `−ln z − γ` at `0`
  have hd : HasDerivAt (fun ε : ℂ => z ^ (-ε) * Gamma (ε + 1))
      (-log z - Real.eulerMascheroniConstant) 0 := by
    have h1 := (hasDerivAt_neg (0 : ℂ)).const_cpow (c := z) (Or.inl (slitPlane_ne_zero hz))
    have h2 : HasDerivAt (fun ε : ℂ => Gamma (ε + 1)) (-Real.eulerMascheroniConstant) 0 := by
      have := hasDerivAt_Gamma_one
      rw [← zero_add (1 : ℂ)] at this
      exact this.comp_add_const 0 1
    convert h1.mul h2 using 1
    simp only [neg_zero, cpow_zero, zero_add, Gamma_one]
    ring
  have hE : Tendsto (fun ε : ℂ => expIntegralE (1 - ε) z) (𝓝[≠] 0) (𝓝 (expIntegralE 1 z)) := by
    have h := ((differentiable_expIntegralE_left hz).continuous.comp
      (continuous_sub_left (1 : ℂ))).tendsto 0
    simp only [Function.comp_def, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℂ => ∑' k : ℕ, (-z) ^ (k + 1) / ((k + 1)! * (ε + (k + 1))))
      (𝓝[≠] 0) (𝓝 (-log z - Real.eulerMascheroniConstant - expIntegralE 1 z)) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero.1 hd).sub hE).congr' ?_
    filter_upwards [eventually_norm_le_half, self_mem_nhdsWithin] with ε hε hε0
    have hεn (n : ℕ) : ε ≠ -n := by
      rintro rfl
      rcases n with _ | n
      · exact hε0 (by simp)
      · rw [norm_neg, Complex.norm_natCast] at hε
        push_cast at hε
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [tsum_pow_succ_div_eq hz hεn]
    simp only [zero_add, neg_zero, cpow_zero, Gamma_one, one_mul, smul_eq_mul]
  have hs : Summable fun k : ℕ => (-z) ^ (k + 1) / ((k + 1)! * (0 + (k + 1))) :=
    .of_norm_bounded (((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial ‖z‖)).mul_left 2)
      fun k => norm_pow_succ_div_le (by simp) k
  have h := hs.hasSum
  rw [tendsto_nhds_unique (tendsto_tsum_pow_succ_div z) hlim] at h
  convert h using 1
  · simp only [zero_add]
  · ring

/-- The exponential series without its constant term: `∑_{j ≥ 0} (−z)^{j+1}/(j + 1)! = e^{−z} − 1`.
-/
private theorem hasSum_neg_pow_succ_div_factorial (z : ℂ) :
    HasSum (fun j : ℕ => (-z) ^ (j + 1) / (j + 1)!) (cexp (-z) - 1) := by
  have h : HasSum (fun j : ℕ => (-z) ^ j / j !) (cexp (-z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-z)
  simpa using (hasSum_nat_add_iff' 1).2 h

/-- **DLMF 8.19.8**: for `n ∈ ℕ` and `z ∈ slitPlane`,
`E_{n+1}(z) = ((−z)ⁿ/n!) (ψ(n + 1) − ln z) − ∑_{k ≠ n} (−z)ᵏ/(k! (k − n))`, with
`ψ = Complex.digamma`. The term `k = n`, which DLMF omits, is `0` here because its denominator
is `0`. -/
theorem hasSum_mul_digamma_sub_log_sub_expIntegralE (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => (-z) ^ k / (k ! * ((k : ℂ) - n)))
      ((-z) ^ n / n ! * (digamma (n + 1) - log z) - expIntegralE (n + 1) z) := by
  induction n with
  | zero =>
    refine (hasSum_nat_add_iff' 1).1 ?_
    convert hasSum_neg_eulerMascheroniConstant_sub_log_sub_expIntegralE_one hz using 1
    · funext k
      push_cast
      ring
    · simp [digamma_one]
  | succ n ih =>
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hrec := expIntegralE_add_one ((n : ℂ) + 1) hz
    have hψ : digamma ((n + 1 : ℕ) + 1) = digamma (n + 1) + ((n : ℂ) + 1)⁻¹ := by
      rw [digamma_nat_add_one, digamma_nat_add_one, harmonic_succ]
      push_cast
      ring
    have hsum := ((ih.mul_left (-z)).sub
      ((hasSum_neg_pow_succ_div_factorial z).update n 0)).mul_left ((n : ℂ) + 1)⁻¹
    refine (hasSum_nat_add_iff' 1).1 ?_
    convert hsum using 1
    · funext j
      rcases eq_or_ne j n with rfl | hj
      · simp
      · have hjn : (j : ℂ) - n ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hj)
        have hj0 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
        have hf : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
        rw [Function.update_of_ne hj, Nat.factorial_succ]
        push_cast
        rw [show (j : ℂ) + 1 - (n + 1) = j - n by ring]
        field_simp
        ring
    · have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have hE : expIntegralE ((n : ℂ) + 1 + 1) z =
          ((n : ℂ) + 1)⁻¹ * (cexp (-z) - z * expIntegralE (n + 1) z) := by
        field_simp
        linear_combination hrec
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, Nat.cast_zero, zero_sub, Nat.factorial_succ, hψ]
      push_cast
      rw [hE]
      field_simp
      ring

/-- **DLMF 8.19.7**: for `n ∈ ℕ` and `z ∈ slitPlane`,
`E_{n+1}(z) = ((−z)ⁿ/n!) E₁(z) + (e^{−z}/n!) ∑_{k < n} (n − k − 1)! (−z)ᵏ`. DLMF states it for
orders `n + 1 ≥ 2`; at `n = 0` it reads `E₁ = E₁`. -/
theorem expIntegralE_natCast_add_one (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE (n + 1) z = (-z) ^ n / n ! * expIntegralE 1 z +
      cexp (-z) / n ! * ∑ k ∈ range n, ((n - k - 1)! : ℂ) * (-z) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hrec := expIntegralE_add_one ((n : ℂ) + 1) hz
    rw [ih] at hrec
    have hsum : ∑ k ∈ range (n + 1), ((n + 1 - k - 1)! : ℂ) * (-z) ^ k =
        n ! + -z * ∑ k ∈ range n, ((n - k - 1)! : ℂ) * (-z) ^ k := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · refine sum_congr rfl fun k _ => ?_
        rw [show n + 1 - (k + 1) - 1 = n - k - 1 by omega, pow_succ]
        ring
    rw [hsum, Nat.factorial_succ]
    push_cast
    apply mul_left_cancel₀ hn
    rw [eq_sub_of_add_eq hrec]
    field_simp
    ring

/-- `‖(−z)ᵏ/(k! k)‖ ≤ ‖z‖ᵏ/k!`; the term `k = 0` is `0`. -/
private theorem norm_neg_pow_div_factorial_mul_le (z : ℂ) (k : ℕ) :
    ‖(-z) ^ k / (k ! * k)‖ ≤ ‖z‖ ^ k / k ! := by
  rcases k with _ | k
  · simp
  simp only [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
  have hf : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
  rw [div_le_div_iff₀ (by positivity) hf]
  nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (pow_nonneg (norm_nonneg z) (k + 1)) hf.le)]

/-- The `(j + 1)`-th term of the Cauchy product of `∑ −(−z)ᵏ/(k! k)` with `e^z`, using
`C(n, j + 1) (j + 1)! (n − j − 1)! = n!`. -/
private theorem neg_pow_succ_div_mul_pow_div (z : ℂ) {n j : ℕ} (hj : j < n) :
    -((-z) ^ (j + 1) / ((j + 1)! * ((j + 1 : ℕ) : ℂ))) * (z ^ (n - (j + 1)) / (n - (j + 1))!) =
      z ^ n / n ! * ((-1) ^ j * (n.choose (j + 1) : ℂ) / (j + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
  have hc := Nat.choose_mul_factorial_mul_factorial (n := j + 1 + m) (k := j + 1) (by omega)
  rw [show j + 1 + m - (j + 1) = m by omega] at hc
  have hc' : ((j + 1 + m).choose (j + 1) : ℂ) * (j + 1)! * m ! = (j + 1 + m)! := by
    exact_mod_cast hc
  rw [show j + 1 + m - (j + 1) = m by omega, ← hc', neg_pow z (j + 1), pow_succ (-1 : ℂ) j,
    pow_add z (j + 1) m]
  have h1 : ((j + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h4 : ((j + 1 + m).choose (j + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  push_cast
  field_simp

/-- **DLMF 6.6.3**, in the form `∑ ψ(k + 1) zᵏ/k! = e^z (E₁(z) + ln z)` for `z ∈ slitPlane`, with
`ψ = Complex.digamma`. -/
theorem hasSum_pow_div_factorial_mul_digamma {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => z ^ k / k ! * digamma (k + 1)) (cexp z * (expIntegralE 1 z + log z)) := by
  set g : ℕ → ℂ := fun k => -((-z) ^ k / (k ! * k)) with hg
  set e : ℕ → ℂ := fun k => z ^ k / k ! with he
  have hgs : HasSum g (expIntegralE 1 z + log z + Real.eulerMascheroniConstant) := by
    convert (hasSum_mul_digamma_sub_log_sub_expIntegralE 0 hz).neg using 1
    · simp [hg]
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
        zero_add, digamma_one]
      ring
  have hes : HasSum e (cexp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hen : Summable fun k => ‖e k‖ := by
    refine (Real.summable_pow_div_factorial ‖z‖).congr fun k => ?_
    simp [he, norm_pow]
  have hgn : Summable fun k => ‖g k‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      simpa [hg, he, norm_pow] using norm_neg_pow_div_factorial_mul_le z k) hen
  have hC := hasSum_sum_range_mul_of_summable_norm hgn hen
  rw [hgs.tsum_eq, hes.tsum_eq] at hC
  convert hC.add (hes.mul_left (-(Real.eulerMascheroniConstant : ℂ))) using 1
  · funext n
    simp only [hg, he]
    rw [sum_range_succ', sum_congr rfl fun j hj => neg_pow_succ_div_mul_pow_div z
      (mem_range.1 hj), ← mul_sum, ← ratCast_harmonic_eq_sum_range_choose, digamma_nat_add_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, mul_zero, div_zero,
      neg_zero, zero_mul, Nat.sub_zero]
    ring
  · ring

/-- **DLMF 8.19.9**: for `n ∈ ℕ` and `z ∈ slitPlane`,
`E_{n+1}(z) = ((−1)^{n+1} zⁿ/n!) ln z + (e^{−z}/n!) ∑_{k < n} (n − k − 1)! (−z)ᵏ
  + (e^{−z} (−z)ⁿ/n!) ∑_{k ≥ 0} ψ(k + 1) zᵏ/k!`. -/
theorem expIntegralE_natCast_add_one_eq_tsum_digamma (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralE (n + 1) z = (-1) ^ (n + 1) * z ^ n / n ! * log z +
      cexp (-z) / n ! * ∑ k ∈ range n, ((n - k - 1)! : ℂ) * (-z) ^ k +
      cexp (-z) * (-z) ^ n / n ! * ∑' k : ℕ, z ^ k / k ! * digamma (k + 1) := by
  have he : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [(hasSum_pow_div_factorial_mul_digamma hz).tsum_eq, expIntegralE_natCast_add_one n hz,
    neg_pow z n, pow_succ]
  linear_combination (-((-1) ^ n * z ^ n / n ! * (expIntegralE 1 z + log z))) * he

/-! ### The incomplete Gamma function at the nonpositive integers -/

/-- **DLMF 8.4.15**, first form: for `n ∈ ℕ` and `z ∈ slitPlane`,
`Γ(−n, z) = ((−1)ⁿ/n!) (E₁(z) − e^{−z} ∑_{k < n} (−1)ᵏ k!/z^{k+1})`. -/
theorem upperIncompleteGamma_neg_natCast (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    upperIncompleteGamma (-n) z = (-1) ^ n / n ! *
      (expIntegralE 1 z - cexp (-z) * ∑ k ∈ range n, (-1) ^ k * (k ! : ℂ) / z ^ (k + 1)) := by
  have hz0 := slitPlane_ne_zero hz
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h := cpow_one_sub_mul_expIntegralE ((n : ℂ) + 1) hz0
  rw [show 1 - ((n : ℂ) + 1) = -n by ring, cpow_neg, cpow_natCast,
    expIntegralE_natCast_add_one n hz] at h
  rw [← h]
  -- reflect the finite sum, `k ↦ n − 1 − k`
  have hsum : ∑ k ∈ range n, ((n - k - 1)! : ℂ) * (-z) ^ k =
      -((-1) ^ n * z ^ n * ∑ k ∈ range n, (-1) ^ k * (k ! : ℂ) / z ^ (k + 1)) := by
    rw [mul_sum, ← sum_neg_distrib, ← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨j, rfl⟩ : ∃ j, n = k + j + 1 := ⟨n - k - 1, by have := mem_range.1 hk; omega⟩
    rw [show k + j + 1 - 1 - k = j by omega, show k + j + 1 - j - 1 = k by omega, neg_pow,
      show k + j + 1 = j + (k + 1) by ring,
      pow_add z, pow_add (-1 : ℂ) j, pow_succ (-1 : ℂ) k]
    have hzk : z ^ (k + 1) ≠ 0 := pow_ne_zero _ hz0
    have hk2 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    linear_combination (-1 : ℂ) * hk2
  rw [hsum, neg_pow z n]
  have hzn : z ^ n ≠ 0 := pow_ne_zero _ hz0
  field_simp
  ring

/-- **DLMF 8.4.15**, second form: for `n ∈ ℕ` and `z ∈ slitPlane`,
`Γ(−n, z) = ((−1)ⁿ/n!) (ψ(n + 1) − ln z) − z^{−n} ∑_{k ≠ n} (−z)ᵏ/(k! (k − n))`. The term
`k = n`, which DLMF omits, is `0` here because its denominator is `0`. -/
theorem hasSum_mul_upperIncompleteGamma_neg_natCast (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => (-z) ^ k / (k ! * ((k : ℂ) - n)))
      (z ^ n * ((-1) ^ n / n ! * (digamma (n + 1) - log z) - upperIncompleteGamma (-n) z)) := by
  have hz0 := slitPlane_ne_zero hz
  have h := cpow_one_sub_mul_expIntegralE ((n : ℂ) + 1) hz0
  rw [show 1 - ((n : ℂ) + 1) = -n by ring, cpow_neg, cpow_natCast] at h
  convert hasSum_mul_digamma_sub_log_sub_expIntegralE n hz using 1
  rw [← h, neg_pow z n, mul_sub, mul_inv_cancel_left₀ (pow_ne_zero _ hz0)]
  ring

/-! ### The limit at the origin -/

/-- `z E₁(z) → 0` as `z → 0` in `slitPlane`: by DLMF 8.19.8 at `n = 1`,
`|E₁(z)| ≤ γ + |ln z| + e^{|z|}`, and `z ln z → 0`. -/
private theorem tendsto_mul_expIntegralE_one :
    Tendsto (fun z => z * expIntegralE 1 z) (𝓝[slitPlane] 0) (𝓝 0) := by
  set F : ℝ → ℝ := fun x => Real.eulerMascheroniConstant * x + |x * Real.log x| + π * x +
    x * Real.exp x with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop (disch := exact Real.continuous_mul_log)
  have hlim : Tendsto (fun z : ℂ => F ‖z‖) (𝓝[slitPlane] 0) (𝓝 0) := by
    have h := (hFc.tendsto 0).comp (tendsto_norm_zero (E := ℂ))
    simp only [hF, mul_zero, zero_mul, Real.log_zero, abs_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hT := (hasSum_mul_digamma_sub_log_sub_expIntegralE 0 hz).norm_le_of_bounded
    (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ‖z‖)
    (fun k => by simpa using norm_neg_pow_div_factorial_mul_le z k)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
    zero_add, digamma_one] at hT
  have hlog := Complex.norm_log_le_abs_log_norm_add_pi z
  have hE : ‖expIntegralE 1 z‖ ≤ Real.eulerMascheroniConstant + ‖log z‖ + Real.exp ‖z‖ := by
    have h := norm_sub_le (-(Real.eulerMascheroniConstant : ℂ) - log z)
      (-(Real.eulerMascheroniConstant : ℂ) - log z - expIntegralE 1 z)
    rw [sub_sub_cancel] at h
    refine h.trans (add_le_add ((norm_sub_le _ _).trans ?_) hT)
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg
      (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
  rw [norm_mul, hF]
  dsimp only
  rw [abs_mul, abs_norm]
  calc ‖z‖ * ‖expIntegralE 1 z‖
      ≤ ‖z‖ * (Real.eulerMascheroniConstant + (|Real.log ‖z‖| + π) + Real.exp ‖z‖) := by
        gcongr
        linarith
    _ = _ := by ring

/-- `z E_{n+1}(z) → 0` as `z → 0` in `slitPlane`, by induction through DLMF 8.19.12. -/
private theorem tendsto_mul_expIntegralE_natCast_add_one (n : ℕ) :
    Tendsto (fun z => z * expIntegralE (n + 1) z) (𝓝[slitPlane] 0) (𝓝 0) := by
  induction n with
  | zero => simpa using tendsto_mul_expIntegralE_one
  | succ n ih =>
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hexp : Tendsto (fun z : ℂ => z * cexp (-z)) (𝓝[slitPlane] 0) (𝓝 0) := by
      have h := ((by fun_prop : Continuous fun z : ℂ => z * cexp (-z)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := slitPlane))
      rwa [zero_mul] at h
    have hlim := ((hexp.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul ih)).div_const
      ((n : ℂ) + 1))
    rw [zero_mul, sub_zero, zero_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hrec := expIntegralE_add_one ((n : ℂ) + 1) hz
    rw [id]
    push_cast
    field_simp
    linear_combination -z * hrec

/-- For `Re q > 0`, `z E_q(z) → 0` as `z → 0` in `slitPlane`. -/
theorem tendsto_mul_expIntegralE_zero {q : ℂ} (hq : 0 < q.re) :
    Tendsto (fun z => z * expIntegralE q z) (𝓝[slitPlane] 0) (𝓝 0) := by
  by_cases hΓ : Gamma (1 - q) = 0
  · obtain ⟨n, hn⟩ := (Gamma_eq_zero_iff _).1 hΓ
    rw [show q = n + 1 by linear_combination -hn]
    exact tendsto_mul_expIntegralE_natCast_add_one n
  -- away from the positive integers, `z E_q(z) = Γ(1 − q) (z^q − z γ*(1 − q, z))`
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have hpow : Tendsto (fun z : ℂ => z ^ q) (𝓝[slitPlane] 0) (𝓝 0) := by
    have h := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl (by simp)) hq).tendsto
    rw [zero_cpow hq0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hγ := ((differentiable_tricomiIncompleteGamma (1 - q)).continuous.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := slitPlane))
  have hlim := (hpow.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hγ)).const_mul
    (Gamma (1 - q))
  rw [zero_mul, sub_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 := slitPlane_ne_zero hz
  have h := tricomiIncompleteGamma_one_sub q hz
  have hpow' : z ^ q = z * z ^ (q - 1) := by
    rw [cpow_sub _ _ hz0, cpow_one]
    field_simp
  rw [h, hpow', id]
  field_simp
  ring

/-- **DLMF 8.19.6**: for `Re p > 1`, `E_p(z) → 1/(p − 1)` as `z → 0` in `slitPlane`. -/
theorem tendsto_expIntegralE_zero {p : ℂ} (hp : 1 < p.re) :
    Tendsto (expIntegralE p) (𝓝[slitPlane] 0) (𝓝 (p - 1)⁻¹) := by
  have hq : 0 < (p - 1).re := by simp [hp]
  have hp1 : p - 1 ≠ 0 := fun h => by simp [h] at hq
  have hexp : Tendsto (fun z : ℂ => cexp (-z)) (𝓝[slitPlane] 0) (𝓝 1) := by
    simpa using (continuous_neg.cexp.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hlim := (hexp.sub (tendsto_mul_expIntegralE_zero hq)).div_const (p - 1)
  rw [sub_zero, one_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hrec := expIntegralE_add_one (p - 1) hz
  rw [sub_add_cancel] at hrec
  field_simp
  linear_combination -hrec

/-- **DLMF 8.19.6**: for `Re p > 1`, the extension of `E_p` by `E_p(0) = 1/(p − 1)` is continuous
on `slitPlane ∪ {0}`. (The value of `TauCeti.expIntegralE p` itself at `0` is `0`.) -/
theorem continuousOn_update_expIntegralE_zero {p : ℂ} (hp : 1 < p.re) :
    ContinuousOn (Function.update (expIntegralE p) 0 (p - 1)⁻¹) (insert 0 slitPlane) := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [continuousWithinAt_insert_self, ContinuousWithinAt, Function.update_self]
    refine (tendsto_expIntegralE_zero hp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Function.update_of_ne (slitPlane_ne_zero hw)]
  · have hz' : z ∈ slitPlane := (mem_insert_iff.1 hz).resolve_left hz0
    refine ((continuousAt_update_of_ne hz0).2 ?_).continuousWithinAt
    exact (differentiableOn_expIntegralE p).continuousOn.continuousAt
      (isOpen_slitPlane.mem_nhds hz')

/-- **DLMF 8.19.3 on the closed half-plane**: for `Re p > 1` and `Re z ≥ 0`, the extension of `E_p`
by `E_p(0) = 1/(p − 1)` is `∫₁^∞ e^{−zt} t^{−p} dt`. For `Re z > 0` and every `p` see
`TauCeti.expIntegralE_eq_integral`. -/
theorem update_expIntegralE_zero_eq_integral {p z : ℂ} (hp : 1 < p.re) (hz : 0 ≤ z.re) :
    Function.update (expIntegralE p) 0 (p - 1)⁻¹ z =
      ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * (t : ℂ) ^ (-p) := by
  -- both sides are the limits of their values at `z + ε` as `ε → 0+`
  have hre {ε : ℝ} (hε : 0 < ε) : 0 < (z + ε).re := by
    rw [add_re, ofReal_re]
    exact add_pos_of_nonneg_of_pos hz hε
  have hshift : Tendsto (fun ε : ℝ => z + ε) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun ε : ℝ => z + ε := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : z ∈ insert 0 slitPlane := by
    rw [mem_insert_iff, or_iff_not_imp_left, mem_slitPlane_iff_not_le_zero]
    exact fun h0 hle => h0 (Complex.ext (le_antisymm (Complex.le_def.1 hle).1 hz)
      (Complex.le_def.1 hle).2)
  have hleft := (continuousOn_update_expIntegralE_zero hp z hmem).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hshift, by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mem_insert_of_mem _ (mem_slitPlane_iff.2 (Or.inl (hre hε)))⟩)
  have hright : Tendsto (fun ε : ℝ => ∫ t in Ioi (1 : ℝ), cexp (-((z + ε) * t)) * (t : ℂ) ^ (-p))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * (t : ℂ) ^ (-p))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => t ^ (-p.re))
      (.of_forall fun ε => by fun_prop) ?_
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) (.of_forall fun t => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := one_pos.trans ht
      rw [norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos ht0, neg_re, neg_re, re_mul_ofReal]
      exact mul_le_of_le_one_left (by positivity)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hre hε).le ht0.le)))
    · exact ((hshift.mul_const (t : ℂ)).neg.cexp).mul_const _
  refine tendsto_nhds_unique (hleft.congr' ?_) hright
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h0 : z + ε ≠ 0 := fun h => (hre hε).ne' (by rw [h, zero_re])
  rw [Function.comp_apply, Function.update_of_ne h0, expIntegralE_eq_integral p (hre hε)]

end TauCeti
