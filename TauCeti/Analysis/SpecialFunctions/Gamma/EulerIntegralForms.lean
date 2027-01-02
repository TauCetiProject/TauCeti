/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Series
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Series
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Scaled, split and subtracted Euler integrals

Five transforms of Euler's integral `Γ(z) = ∫₀^∞ t^{z-1} e^{-t} dt`, `Re z > 0`
(DLMF 5.9.1–5.9.5):

* the scaled integral `∫₀^∞ exp(-z t^μ) t^{ν-1} dt = μ⁻¹ Γ(ν/μ) z^{-ν/μ}` for real `μ > 0`,
  `Re ν > 0`, `Re z > 0` (DLMF 5.9.1), from the complex-rate Gamma integral by `u = t^μ`;
* the two-sided integral `∫_ℝ |t|^{2z-1} e^{-ct²} dt = c^{-z} Γ(z)` for real `c > 0`, `Re z > 0`
  (DLMF 5.9.3);
* Prym's decomposition `Γ(z) = ∫₁^∞ t^{z-1} e^{-t} dt + ∑ₖ (-1)ᵏ/((z + k) k!)` for `z` off the
  poles (DLMF 5.9.4), from the incomplete Gamma series at argument `1`;
* the Cauchy–Saalschütz integral `Γ(z) = ∫₀^∞ t^{z-1} (e^{-t} - ∑_{k ≤ n} (-t)ᵏ/k!) dt` in the
  strip `-n - 1 < Re z < -n` (DLMF 5.9.5), from Prym's decomposition: on `(1, ∞)` each power
  `t^{z+k-1}`, `k ≤ n`, integrates to `-1/(z + k)`, and on `(0, 1]` the tail of the exponential
  series integrates to the remaining terms of Prym's series;
* the integral in logarithmic coordinates `∫_ℝ e^{a c} exp(-x e^c) dc = Γ(a) x^(-a)` for
  `Re a > 0`, `Re x > 0`, from the complex-rate Gamma integral by `t = e^c`.

## Main results

* `Complex.integral_Ioi_exp_neg_mul_rpow`: DLMF 5.9.1.
* `Complex.integral_abs_cpow_mul_exp_neg_sq`: DLMF 5.9.3.
* `Complex.integrableOn_cpow_mul_exp_neg_Ioi_one`: the integral in Prym's decomposition converges
  for every `z`.
* `Complex.hasSum_prym`: Prym's series converges to `Γ(z) - ∫₁^∞ t^{z-1} e^{-t} dt` off the poles.
* `Complex.Gamma_eq_integral_Ioi_one_add_tsum`: Prym's decomposition, DLMF 5.9.4.
* `Complex.Gamma_eq_integral_exp_sub_taylor`: the Cauchy–Saalschütz integral, DLMF 5.9.5.
* `TauCeti.integral_cexp_mul_mul_cexp_neg_mul_exp`: Euler's integral in logarithmic coordinates,
  with its integrability `TauCeti.integrable_cexp_mul_mul_cexp_neg_mul_exp`.

## References

* NIST Digital Library of Mathematical Functions, §5.9, <https://dlmf.nist.gov/5.9>.
* N. M. Temme, *Special Functions*, Wiley, 1996, §3.2.1, p. 43 and §3.2.2, pp. 44–45.
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., 1927, §12.21, p. 243.

The proofs are adapted from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>
(`DLMF/Gamma/IntegralRepresentations/PrymAndOscillatory.lean` and `HankelAndGaussian.lean`).
-/

public section

noncomputable section

open MeasureTheory Set Filter

open scoped Topology Nat

namespace Complex

/-- **The scaled Euler integral** (DLMF 5.9.1): for real `μ > 0`, `Re ν > 0` and `Re z > 0`,
`∫₀^∞ exp(-z t^μ) t^{ν-1} dt = μ⁻¹ Γ(ν/μ) z^{-ν/μ}`. -/
theorem integral_Ioi_exp_neg_mul_rpow {μ : ℝ} (hμ : 0 < μ) {ν z : ℂ} (hν : 0 < ν.re)
    (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), exp (-z * (t : ℂ) ^ (μ : ℂ)) * (t : ℂ) ^ (ν - 1) =
      1 / μ * Gamma (ν / μ) * z ^ (-(ν / μ)) := by
  have hνμ : 0 < (ν / μ).re := by rw [div_ofReal_re]; exact div_pos hν hμ
  have h := mellin_comp_rpow (fun t : ℝ => exp (-(z * t))) ν μ
  simp only [mellin, smul_eq_mul, abs_of_pos hμ, real_smul, ofReal_inv,
    integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hνμ hz] at h
  rw [one_div, mul_assoc, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [ofReal_cpow ht.le, neg_mul, mul_comm]

/-- **The two-sided Gaussian Euler integral** (DLMF 5.9.3): for real `c > 0` and `Re z > 0`,
`∫_ℝ |t|^{2z-1} e^{-ct²} dt = c^{-z} Γ(z)`. -/
theorem integral_abs_cpow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ, ((|t| : ℝ) : ℂ) ^ (2 * z - 1) * Real.exp (-c * t ^ 2) = (c : ℂ) ^ (-z) * Gamma z := by
  have h := integral_Ioi_exp_neg_mul_rpow two_pos (ν := 2 * z) (z := c) (by simpa using hz)
    (by simpa using hc)
  simp only [ofReal_ofNat, mul_div_cancel_left₀ z (two_ne_zero : (2 : ℂ) ≠ 0)] at h
  have habs := TauCeti.integral_comp_abs_eq_two_smul
    (f := fun y : ℝ => (y : ℂ) ^ (2 * z - 1) * (Real.exp (-c * y ^ 2) : ℂ))
  simp only [sq_abs] at habs
  rw [habs,
    setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ =>
      exp (-c * (t : ℂ) ^ (2 : ℂ)) * (t : ℂ) ^ (2 * z - 1)) fun t _ => by
        simp only [ofReal_exp, ofReal_mul, ofReal_neg, ofReal_pow, cpow_ofNat]
        ring,
    h, real_smul]
  push_cast
  ring

/-! ### Prym's decomposition -/

/-- The upper part `t ↦ t^{z-1} e^{-t}` of Euler's integral is integrable on `(1, ∞)` for every
`z`. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi_one (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * Real.exp (-t)) (Ioi 1) := by
  simpa [ofReal_exp] using
    integrableOn_cpow_mul_exp_neg_mul_Ioi_of_pos (z - 1) (z := 1) (by simp) zero_lt_one

/-- Absorb the power from the exponential series into the power in Euler's integrand. -/
private theorem prym_term_eq (z : ℂ) {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1) =
      (t : ℂ) ^ (z - 1) * ((-(t : ℂ)) ^ k / (k ! : ℂ)) := by
  rw [add_sub_right_comm, cpow_add _ _ (ofReal_ne_zero.2 ht), cpow_natCast, neg_pow]
  ring

/-- Prym's series `∑ₖ (-1)ᵏ/((z + k) k!)` sums to `Γ(z) - ∫₁^∞ t^{z-1} e^{-t} dt` for
`z ∉ {0, -1, -2, …}`: the incomplete Gamma series at argument `1`. -/
theorem hasSum_prym {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasSum (fun k : ℕ => (-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ)))
      (Gamma z - ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * Real.exp (-t)) := by
  have h := hasSum_Gamma_sub_upperIncompleteGamma hz (z := (1 : ℝ)) (by simp)
  rw [upperIncompleteGamma_ofReal] at h
  simpa only [ofReal_one, one_cpow, mul_one, ofReal_exp, ofReal_neg,
    mul_comm (↑(_ !) : ℂ)] using h

/-- **Prym's decomposition** (DLMF 5.9.4): for `z ∉ {0, -1, -2, …}`, `t ↦ t^{z-1} e^{-t}` is
integrable on `(1, ∞)` and `Γ(z) = ∫₁^∞ t^{z-1} e^{-t} dt + ∑ₖ (-1)ᵏ/((z + k) k!)`. -/
theorem Gamma_eq_integral_Ioi_one_add_tsum {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * Real.exp (-t)) (Ioi 1) ∧
    Gamma z =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * Real.exp (-t)) +
        ∑' k : ℕ, (-1) ^ k / ((z + k) * k.factorial) :=
  ⟨integrableOn_cpow_mul_exp_neg_Ioi_one z,
    sub_eq_iff_eq_add'.mp (hasSum_prym hz).tsum_eq.symm⟩

/-- For `t ≠ 0`, the subtracted integrand is `t^{z-1} e^{-t}` minus the first `n + 1` terms
`(-1)ᵏ t^{z+k-1}/k!` of its series. -/
private theorem cpow_mul_exp_sub_taylor_eq (n : ℕ) (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (t : ℂ) ^ (z - 1) * (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)) =
      (t : ℂ) ^ (z - 1) * Real.exp (-t) -
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1) := by
  simp only [ofReal_sum, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  exact (prym_term_eq z ht k).symm

/-- On `(1, ∞)`, for `Re z < -n`, the subtracted integrand is integrable with integral
`∫₁^∞ t^{z-1} e^{-t} dt + ∑_{k ≤ n} (-1)ᵏ/((z + k) k!)`. -/
private theorem integral_Ioi_one_cpow_mul_exp_sub_taylor {n : ℕ} {z : ℂ} (hhi : z.re < -n) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ))) (Ioi 1) ∧
    ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)) =
        (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * Real.exp (-t)) +
          ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ)) := by
  have hpow (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      IntegrableOn (fun t : ℝ => (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1)) (Ioi 1) ∧
      ∫ t in Ioi (1 : ℝ), (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1) =
        -((-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ))) := by
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hre : (z + k - 1).re < -1 := by simp only [sub_re, add_re, natCast_re, one_re]; linarith
    have hzk : z + k ≠ 0 := fun h => by
      have := congrArg re h; simp only [add_re, natCast_re, zero_re] at this; linarith
    have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    refine ⟨(integrableOn_Ioi_cpow_of_lt hre zero_lt_one).const_mul _, ?_⟩
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre zero_lt_one, sub_add_cancel, ofReal_one,
      one_cpow]
    field_simp
  have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)))
      (fun t => (t : ℂ) ^ (z - 1) * Real.exp (-t) -
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1)) (Ioi 1) :=
    fun t (ht : 1 < t) => cpow_mul_exp_sub_taylor_eq n z (zero_lt_one.trans ht).ne'
  have hsum := integrable_finsetSum _ fun k hk => (hpow k hk).1
  refine ⟨((integrableOn_cpow_mul_exp_neg_Ioi_one z).sub hsum).congr_fun heq.symm
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub
    (integrableOn_cpow_mul_exp_neg_Ioi_one z) hsum, integral_finsetSum _ fun k hk => (hpow k hk).1,
    Finset.sum_congr rfl fun k hk => (hpow k hk).2, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- **The Cauchy–Saalschütz integral** (DLMF 5.9.5): for `n : ℕ` and `-n - 1 < Re z < -n`,
`Γ(z) = ∫₀^∞ t^{z-1} (e^{-t} - ∑_{k ≤ n} (-t)ᵏ/k!) dt`. -/
theorem Gamma_eq_integral_exp_sub_taylor {n : ℕ} {z : ℂ} (hlo : -((n : ℝ) + 1) < z.re)
    (hhi : z.re < -n) :
    Gamma z =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) *
        (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ)) := by
  have ha := Real.ne_neg_natCast_of_mem_Ioo (k := n) (a := z.re) ⟨hlo, hhi⟩
  have hz (m : ℕ) : z ≠ -m := by
    intro heq
    apply ha m
    simpa using congrArg re heq
  let k (j : ℕ) := j + (n + 1)
  let c (j : ℕ) := (-1 : ℂ) ^ k j / (k j)!
  let g (t : ℝ) : ℂ := Real.exp (-t) -
    ∑ i ∈ Finset.range (n + 1), ((-t) ^ i / i.factorial : ℝ)
  have hk (j : ℕ) (_ : c j ≠ 0) : 0 < z.re + k j := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hg (t : ℝ) (_ : t ∈ Ioc (0 : ℝ) 1) :
      HasSum (fun j => (t : ℂ) ^ k j * c j) (g t) := by
    have h := hasSum_ofReal.mpr (Real.hasSum_pow_add_div_factorial (n + 1) (-t))
    rw [ofReal_sub] at h
    refine h.congr_fun fun j => ?_
    simp only [c, k, ofReal_div, ofReal_pow, ofReal_neg, ofReal_natCast]
    rw [neg_pow (t : ℂ), mul_comm, div_mul_eq_mul_div]
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (TauCeti.intervalIntegrable_cpow_mul_of_hasSum (a := z) hk hg)
  have htail := (TauCeti.hasSum_integral_cpow_mul (a := z) hk hg).tsum_eq.symm
  rw [intervalIntegral.integral_of_le zero_le_one] at htail
  simp only [g, c, k, ← div_mul_eq_div_div_swap] at htail
  rw [(Gamma_eq_integral_Ioi_one_add_tsum hz).2, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint
      (integral_Ioi_one_cpow_mul_exp_sub_taylor hhi).1,
    htail,
    (integral_Ioi_one_cpow_mul_exp_sub_taylor hhi).2,
    ← (hasSum_prym hz).summable.sum_add_tsum_nat_add (n + 1)]
  push_cast
  ring

end Complex

namespace TauCeti

open Complex

/-- The integrand `e^{a c} exp(-x e^c)` is `e^c • g(e^c)` for the Gamma integrand
`g(t) = t^(a - 1) exp(-x t)`. -/
private theorem cexp_mul_mul_cexp_neg_mul_exp (a x : ℂ) (c : ℝ) :
    cexp (a * c) * cexp (-(x * Real.exp c)) =
      Real.exp c • (((Real.exp c : ℝ) : ℂ) ^ (a - 1) * cexp (-(x * (Real.exp c : ℝ)))) := by
  rw [ofReal_exp_cpow, real_smul, ← mul_assoc, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  ring_nf

/-- The function `c ↦ e^{a c} exp(-x e^c)` is integrable on `ℝ` when `Re a > 0` and `Re x > 0`. -/
theorem integrable_cexp_mul_mul_cexp_neg_mul_exp {a : ℂ} (ha : 0 < a.re) {x : ℂ} (hx : 0 < x.re) :
    Integrable fun c : ℝ ↦ cexp (a * c) * cexp (-(x * Real.exp c)) := by
  simp_rw [cexp_mul_mul_cexp_neg_mul_exp]
  exact (integrable_comp_exp fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(x * t))).2
    (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hx)

/-- **Euler's integral in logarithmic coordinates.** For `Re a > 0` and `Re x > 0`,
`∫_ℝ e^{a c} exp(-x e^c) dc = Γ(a) x^(-a)`. -/
theorem integral_cexp_mul_mul_cexp_neg_mul_exp {a : ℂ} (ha : 0 < a.re) {x : ℂ} (hx : 0 < x.re) :
    ∫ c : ℝ, cexp (a * c) * cexp (-(x * Real.exp c)) = Gamma a * x ^ (-a) := by
  simp_rw [cexp_mul_mul_cexp_neg_mul_exp]
  rw [integral_comp_exp fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(x * t)),
    integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos ha hx]

end TauCeti
