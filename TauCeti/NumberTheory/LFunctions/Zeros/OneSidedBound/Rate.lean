/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.LogDecay
import TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem
import TauCeti.NumberTheory.Chebyshev.TwistedResidueClass
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Asymptotic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Laplace

/-!
# Logarithmic decay of the signed prime remainder

`eventually_abs_primeRemainder_le_log_rpow` bounds the signed prime remainder by any
inverse power of the logarithm. This controls the terms at the larger cutoff in a
two-cutoff prime sum. Partial summation transfers the prime number theorem at moduli
`q` and `q * d` to the signed remainder; the zero limit identifies the centering constant.

The signed application is `New.eventually_abs_primeRemainder_le` in
`grh/src/New/Reduction/Zeros/PrimeNumberTheorem.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, revision `72fead1`).
-/

public section

open Asymptotics Filter Finset Real
open scoped Nat Topology

namespace TauCeti.OneSidedBound

/-- For an odd prime `d` coprime to the nonzero modulus `q`, the absolute signed prime
remainder is at most `(log y) ^ (-B)` for sufficiently large real cutoffs `y`, for every
real exponent `B`. -/
theorem eventually_abs_primeRemainder_le_log_rpow (d q : ℕ) [Fact d.Prime] [NeZero q]
    (hd : d ≠ 2) (hq : q.Coprime d) (B : ℝ) :
    ∀ᶠ y : ℝ in atTop, |primeRemainder d q y| ≤ Real.log y ^ (-B) := by
  let k : ℕ := ⌈B⌉₊ + 2
  have hψ (m : ℕ) (b : ZMod m) (hb : IsUnit b) :
      (fun t ↦ Chebyshev.psiAP m b t - t / m.totient) =O[atTop] fun t ↦ t / log t ^ (k : ℝ) := by
    obtain ⟨C, -, h⟩ := Chebyshev.exists_abs_psiAP_sub_div_totient_le_div_log_pow m k
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    simpa only [Real.norm_eq_abs, rpow_natCast, abs_of_nonneg
      (div_nonneg (by linarith : 0 ≤ t) (pow_nonneg (log_nonneg (by linarith : 1 ≤ t)) k)),
      mul_div_assoc] using h b hb t ht
  let χ : DirichletCharacter ℂ d := (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := DirichletCharacter.quadraticChar_ringHomComp_ne_one (by simp) hd
  have hE : (fun t : ℝ ↦ (∑ n ∈ Icc 1 ⌊t⌋₊, (primeWeight d q n : ℂ)) -
      (q.totient : ℂ)⁻¹ * t) =O[atTop] fun t ↦ t / log t ^ (k : ℝ) := by
    refine (Chebyshev.isBigO_sum_residueClass_smul_one_sub_char isUnit_one hq χ hχ
      (hψ q 1 isUnit_one) (hψ (q * d))).congr_left fun t ↦ ?_
    rw [← Icc_add_one_left_eq_Ioc, zero_add]
    have hterm (n : ℕ) : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod q) n •
        (1 - χ (n : ZMod d)) = (primeWeight d q n : ℂ) := by
      by_cases hn : (n : ZMod q) = 1 <;>
        simp [hn, primeWeight_def, ArithmeticFunction.vonMangoldt.residueClass,
          χ, legendreSym, Complex.real_smul]
    simp only [hterm, Complex.real_smul, mul_one, div_eq_inv_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have he (y : ℝ) :
      rieszSum (fun n ↦ (primeWeight d q n : ℂ)) y / (y : ℂ) -
        (q.totient : ℂ)⁻¹ * (log y : ℂ) - logDerivMean d q 1 = (primeRemainder d q y : ℂ) := by
    rw [ofReal_primeRemainder_eq, div_eq_inv_mul (log y : ℂ)]
  have hlim : Tendsto (fun y ↦ (primeRemainder d q y : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_primeRemainder d q hd hq)
  have hc := hlim.add_const (logDerivMean d q 1)
  rw [zero_add] at hc
  have hO := (isBigO_rieszSum_div_sub_log_sub hE
    (hc.congr fun y ↦ (eq_sub_iff_add_eq.mp (he y).symm))).congr_left he
  have hlt : 1 - (k : ℝ) < -B := by
    push_cast [k]
    linarith [Nat.le_ceil B]
  have ho := hO.trans_isLittleO ((isLittleO_rpow_rpow_atTop hlt).comp_tendsto tendsto_log_atTop)
  filter_upwards [ho.bound zero_lt_one, eventually_gt_atTop (1 : ℝ)] with y hy hy₁
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (rpow_nonneg (log_pos hy₁).le (-B))] using hy

end TauCeti.OneSidedBound
