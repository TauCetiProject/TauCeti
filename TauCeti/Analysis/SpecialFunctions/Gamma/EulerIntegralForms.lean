/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Integral.ComplexRate
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Series
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.DominatedConvergence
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

/-- The `k`-th term `(-1)ᵏ t^{z+k-1}/k!` of the expansion of `t^{z-1} e^{-t}` is integrable on
`(0, 1]` with integral `(-1)ᵏ/((z + k) k!)` and integral of the norm `1/(k! Re(z + k))`, for
`Re (z + k) > 0`. -/
private theorem integral_prym_term {z : ℂ} {k : ℕ} (hk : 0 < (z + k).re) :
    IntegrableOn (fun t : ℝ => (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1)) (Ioc 0 1) ∧
      ∫ t in Ioc (0 : ℝ) 1, (-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1) =
        (-1 : ℂ) ^ k / ((z + k) * (k ! : ℂ)) ∧
      ∫ t in Ioc (0 : ℝ) 1, ‖(-1 : ℂ) ^ k / (k ! : ℂ) * (t : ℂ) ^ (z + k - 1)‖ =
        1 / (k ! * (z + k).re) := by
  have hk' : 0 < z.re + k := by simpa using hk
  have h : 0 < (z + k + (0 : ℂ)).re := by simpa using hk
  refine ⟨?_, ?_, ?_⟩
  · simpa only [cpow_zero, smul_eq_mul, one_mul, mul_comm (_ ^ (_ : ℂ))] using
      TauCeti.integrableOn_Ioc_cpow_smul_cpow_smul h ((-1 : ℂ) ^ k / k !)
  · simpa only [cpow_zero, smul_eq_mul, one_mul, add_zero, div_eq_mul_inv, mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using
      TauCeti.integral_Ioc_cpow_smul_cpow_smul h ((-1 : ℂ) ^ k / k !)
  · rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t => 1 / (k ! : ℝ) * t ^ (z.re + k - 1))
        fun t ht => by
          simp [norm_pow, norm_cpow_eq_rpow_re_of_pos ht.1],
      integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
      Real.zero_rpow hk'.ne', sub_zero]
    simp only [add_re, natCast_re]
    field_simp

/-- Termwise integration of the tail `∑_{k ≥ m} (-1)ᵏ t^{z+k-1}/k!` over `(0, 1]`, for
`Re z + m > 0` and `Re z` off the Gamma poles. -/
private theorem integral_tsum_prym_term {z : ℂ} {m : ℕ} (hm : 0 < z.re + m)
    (ha : ∀ k : ℕ, z.re ≠ -k)
    {g : ℝ → ℂ} (hg : ∀ t ∈ Ioc (0 : ℝ) 1, HasSum (fun j : ℕ =>
      (-1 : ℂ) ^ (j + m) / (j + m)! * (t : ℂ) ^ (z + (j + m : ℕ) - 1)) (g t)) :
    IntegrableOn g (Ioc 0 1) ∧ ∫ t in Ioc (0 : ℝ) 1, g t =
      ∑' j : ℕ, (-1 : ℂ) ^ (j + m) / ((z + (j + m : ℕ)) * (j + m)!) := by
  have hk (j : ℕ) : 0 < (z + (j + m : ℕ)).re := by
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    simp only [add_re, natCast_re, Nat.cast_add]
    linarith
  have hsum : Summable fun j : ℕ => ∫ t in Ioc (0 : ℝ) 1,
      ‖(-1 : ℂ) ^ (j + m) / (j + m)! * (t : ℂ) ^ (z + (j + m : ℕ) - 1)‖ := by
    simp_rw [(integral_prym_term (hk _)).2.2]
    simpa only [add_re, natCast_re, neg_neg, one_pow] using
      (summable_nat_add_iff m).mpr
        (hasSum_Gamma_mul_re_tricomiIncompleteGamma_ofReal ha (-1)).summable
  have hint := fun j => (integral_prym_term (hk j)).1
  refine ⟨TauCeti.integrable_of_hasSum_of_summable_integral_norm hint hsum
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall hg)), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => (hg t ht).tsum_eq.symm),
    ← integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr fun j => by simpa using (integral_prym_term (hk j)).2.1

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
  have hm : 0 < z.re + (n + 1 : ℕ) := by push_cast; linarith
  -- on `(0, 1]` the integrand is the tail of the series of `t^{z-1} e^{-t}`
  have htail := integral_tsum_prym_term hm ha (g := fun t : ℝ => (t : ℂ) ^ (z - 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), ((-t) ^ k / k.factorial : ℝ))) (by
    intro t ht
    have h := hasSum_ofReal.mpr (Real.hasSum_pow_add_div_factorial (n + 1) (-t))
    simp_rw [prym_term_eq z ht.1.ne']
    simpa only [ofReal_sub, ofReal_div, ofReal_pow, ofReal_neg, ofReal_natCast] using
      h.mul_left ((t : ℂ) ^ (z - 1)))
  rw [(Gamma_eq_integral_Ioi_one_add_tsum hz).2, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      htail.1
      (integral_Ioi_one_cpow_mul_exp_sub_taylor hhi).1,
    htail.2,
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
