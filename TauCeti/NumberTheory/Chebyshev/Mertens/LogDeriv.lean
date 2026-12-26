/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.Chebyshev.Mertens.Progression
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.PrimeNumberTransfer

/-!
# The Mertens constants of a progression and `L′/L` at one

For a nontrivial Dirichlet character `χ` modulo `q`, the twisted sum `∑_{n ≤ x} χ(n) Λ(n) / n`
converges to `-(L′/L)(1, χ)`. Combined with the orthogonality of characters, this gives Ramaré's
closed form of the Mertens constant `C(q, a)` of a reduced class `a` modulo `q`
(`Chebyshev.mertensProgressionConstant`):

`C(q, a) = -(1 / φ(q)) (γ + ∑_{p ∣ q} log p / (p - 1) + ∑_{χ ≠ 1} χ(a⁻¹) (L′/L)(1, χ))`,

where `χ(a⁻¹)` is the complex conjugate of `χ(a)`. The principal character contributes Euler's
constant and the primes dividing `q` (`Chebyshev.sum_mertensProgressionConstant`); each
nontrivial character contributes the value at one of the logarithmic derivative of its
`L`-function.

## Main results

* `DirichletCharacter.integrableOn_sum_mul_vonMangoldt_div_sq`: `ψ(t, χ) / t²` is integrable on
  `(1, ∞)` for `χ ≠ 1`.
* `DirichletCharacter.integral_sum_mul_vonMangoldt_div_sq`:
  `∫_1^∞ ψ(t, χ) / t² dt = -(L′/L)(1, χ)` for `χ ≠ 1`.
* `DirichletCharacter.sum_mul_mertensProgressionConstant`:
  `∑_b χ(b) C(q, b) = -(L′/L)(1, χ)` for `χ ≠ 1`.
* `DirichletCharacter.tendsto_sum_mul_vonMangoldt_div`:
  `∑_{n ≤ x} χ(n) Λ(n) / n → -(L′/L)(1, χ)` for `χ ≠ 1`.
* `Chebyshev.ofReal_mertensProgressionConstant_eq_neg_inv_totient_mul`: Ramaré's closed form of
  `C(q, a)` displayed above.

## Implementation notes

The twisted sum is the character combination `∑_b χ(b) L(x; q, b)` of the logarithmic
progression sums `L(x; q, b) = ∑_{n ≤ x, n ≡ b (q)} Λ(n) / n`, so it converges because each of
them does after subtracting `log x / φ(q)` (`Chebyshev.tendsto_logPsiAP_sub_log_div_totient`),
these main terms cancelling since `∑_b χ(b) = 0`. Its limit `∑_b χ(b) C(q, b)` is
`∫_1^∞ ψ(t, χ) / t² dt`, with `ψ(t, χ) = ∑_{n ≤ t} χ(n) Λ(n)`, by the integral formula for the
Mertens constants (`Chebyshev.mertensProgressionConstant_eq_inv_add_integral`). The integrability
of `ψ(t, χ) / t²` comes from the same decomposition into progressions, and then the identity
`DirichletCharacter.rieszSum_add_mul_logDeriv_eq_neg_mul_integral` for the first Riesz sum, at
length one, identifies the integral with `-(L′/L)(1, χ)`.

## References

* O. Ramaré, *Sur un théorème de Mertens*, Manuscripta Math. 108 (2002), 495–513, Corollaire 1.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace DirichletCharacter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The twisted sums below run over `Icc 1 ⌊x⌋₊`, the progression sums over `Ioc 0 ⌊x⌋₊`. -/
private theorem Icc_one_floor_eq_Ioc_zero (x : ℝ) : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ :=
  Icc_add_one_left_eq_Ioc 0 _

/-- For `χ ≠ 1`, the weighted twisted Chebyshev function `ψ(t, χ) / t²` is the combination
`∑_b χ(b) E(t; b)` of the weighted progression errors `E(t; b) = (ψ(t; q, b) - t / φ(q)) / t²`:
the main terms cancel since `∑_b χ(b) = 0`. -/
private theorem sum_mul_vonMangoldt_div_sq_eq (hχ : χ ≠ 1) (t : ℝ) :
    (∑ n ∈ Icc 1 ⌊t⌋₊, χ n * Λ n) / (t : ℂ) ^ 2 =
      ∑ b : ZMod q, χ b * (((Chebyshev.psiAP q b t - t / q.totient) / t ^ 2 : ℝ) : ℂ) := by
  have hψ : ∑ n ∈ Icc 1 ⌊t⌋₊, χ n * (Λ n : ℂ) = ∑ b, χ b * (Chebyshev.psiAP q b t : ℂ) := by
    simp_rw [Icc_one_floor_eq_Ioc_zero, mul_comm (χ _), ← real_smul, Chebyshev.sum_psiAP_smul]
  push_cast
  simp_rw [← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib, hψ, ← sum_mul,
    MulChar.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]

/-- Each term `χ(b) E(t; b)` of `DirichletCharacter.sum_mul_vonMangoldt_div_sq_eq` is
integrable on `(1, ∞)`: for a reduced class `b` by the prime number theorem in the progression,
and otherwise because `χ(b) = 0`. -/
private theorem integrableOn_mul_psiAP_sub_div_totient_div_sq (χ : DirichletCharacter ℂ q)
    (b : ZMod q) :
    IntegrableOn (fun t : ℝ ↦
      χ b * (((Chebyshev.psiAP q b t - t / q.totient) / t ^ 2 : ℝ) : ℂ)) (Ioi 1) := by
  by_cases hb : IsUnit b
  · exact ((Chebyshev.integrableOn_psiAP_sub_div_totient_div_sq hb).ofReal).const_mul _
  · simp only [χ.map_nonunit hb, zero_mul]
    exact integrableOn_zero

/-- For `χ ≠ 1`, the weighted twisted Chebyshev function `ψ(t, χ) / t²` is integrable on
`(1, ∞)`. -/
theorem integrableOn_sum_mul_vonMangoldt_div_sq (hχ : χ ≠ 1) :
    IntegrableOn (fun t : ℝ ↦ (∑ n ∈ Icc 1 ⌊t⌋₊, χ n * Λ n) / (t : ℂ) ^ 2) (Ioi 1) := by
  simp_rw [sum_mul_vonMangoldt_div_sq_eq hχ]
  exact integrable_finsetSum _ fun b _ ↦ integrableOn_mul_psiAP_sub_div_totient_div_sq χ b

/-- For `χ ≠ 1`, the integral of `ψ(t, χ) / t²` over `(1, ∞)` is `-(L′/L)(1, χ)`, where
`ψ(t, χ) = ∑_{n ≤ t} χ(n) Λ(n)`. It is the value at one of the Mellin transform
`-(L′/L)(s, χ) / s = ∫_1^∞ ψ(t, χ) t^{-s-1} dt`. -/
theorem integral_sum_mul_vonMangoldt_div_sq (hχ : χ ≠ 1) :
    ∫ t in Ioi (1 : ℝ), (∑ n ∈ Icc 1 ⌊t⌋₊, χ n * Λ n) / (t : ℂ) ^ 2 =
      -logDeriv (LFunction χ) 1 := by
  have h := χ.rieszSum_add_mul_logDeriv_eq_neg_mul_integral hχ
    (integrableOn_sum_mul_vonMangoldt_div_sq hχ) le_rfl
  rw [TauCeti.rieszSum_eq_zero_of_le_one _ le_rfl, zero_add, ofReal_one, one_mul, neg_one_mul]
    at h
  rw [h, neg_neg]

/-- For `χ ≠ 1`, the Mertens constants `C(q, b)` of the residue classes, weighted by `χ(b)`, add
up to `-(L′/L)(1, χ)`. Only the reduced classes contribute, since `χ` vanishes on the others. -/
theorem sum_mul_mertensProgressionConstant (hχ : χ ≠ 1) :
    ∑ b : ZMod q, χ b * Chebyshev.mertensProgressionConstant q b = -logDeriv (LFunction χ) 1 := by
  rw [← integral_sum_mul_vonMangoldt_div_sq hχ]
  simp_rw [sum_mul_vonMangoldt_div_sq_eq hχ]
  rw [integral_finsetSum _ fun b _ ↦ integrableOn_mul_psiAP_sub_div_totient_div_sq χ b]
  -- For a reduced class, `C(q, b) = 1 / φ(q) + ∫_1^∞ E(t; b) dt`; the terms `χ(b) / φ(q)`
  -- add up to zero.
  have hterm (b : ZMod q) : χ b * Chebyshev.mertensProgressionConstant q b =
      χ b * (q.totient : ℂ)⁻¹ + ∫ t in Ioi (1 : ℝ),
        χ b * (((Chebyshev.psiAP q b t - t / q.totient) / t ^ 2 : ℝ) : ℂ) := by
    by_cases hb : IsUnit b
    · rw [integral_const_mul, integral_complex_ofReal,
        Chebyshev.mertensProgressionConstant_eq_inv_add_integral hb]
      push_cast
      ring
    · simp [χ.map_nonunit hb]
  simp_rw [hterm]
  rw [sum_add_distrib, ← sum_mul, MulChar.sum_eq_zero_of_ne_one hχ, zero_mul, zero_add]

/-- For a nontrivial Dirichlet character `χ`, the twisted sum `∑_{n ≤ x} χ(n) Λ(n) / n` tends to
`-(L′/L)(1, χ)` as `x → ∞`. -/
theorem tendsto_sum_mul_vonMangoldt_div (hχ : χ ≠ 1) :
    Tendsto (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * Λ n / n) atTop
      (𝓝 (-logDeriv (LFunction χ) 1)) := by
  rw [← sum_mul_mertensProgressionConstant hχ]
  -- Subtracting the main terms `χ(b) log x / φ(q)`, which add up to zero, leaves a combination
  -- of the convergent progression sums.
  have heq (x : ℝ) : ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * Λ n / n = ∑ b : ZMod q,
      χ b * ((Chebyshev.logPsiAP q b x - Real.log x / q.totient : ℝ) : ℂ) := by
    push_cast
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, MulChar.sum_eq_zero_of_ne_one hχ, zero_mul,
      sub_zero]
    simp_rw [Icc_one_floor_eq_Ioc_zero, mul_div_assoc, mul_comm (χ _), ← ofReal_natCast,
      ← ofReal_div, ← real_smul, Chebyshev.sum_logPsiAP_smul]
  simp_rw [heq]
  refine tendsto_finsetSum _ fun b _ ↦ ?_
  by_cases hb : IsUnit b
  · exact ((continuous_ofReal.tendsto _).comp
      (Chebyshev.tendsto_logPsiAP_sub_log_div_totient hb)).const_mul _
  · simpa only [χ.map_nonunit hb, zero_mul] using tendsto_const_nhds

end DirichletCharacter

namespace Chebyshev

open DirichletCharacter

open Classical in
/-- **Ramaré's closed form of the Mertens constant of a progression.** For a unit `a` modulo
`q ≥ 1`,
`C(q, a) = -(1 / φ(q)) (γ + ∑_{p ∣ q} log p / (p - 1) + ∑_{χ ≠ 1} χ(a⁻¹) (L′/L)(1, χ))`,
the last sum running over the nontrivial Dirichlet characters modulo `q`; here `χ(a⁻¹)` is the
complex conjugate of `χ(a)`. -/
theorem ofReal_mertensProgressionConstant_eq_neg_inv_totient_mul {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    (mertensProgressionConstant q a : ℂ) = -(q.totient : ℂ)⁻¹ *
      (Real.eulerMascheroniConstant + ∑ p ∈ q.primeFactors, Real.log p / (p - 1) +
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), χ a⁻¹ * logDeriv (LFunction χ) 1) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  -- Orthogonality of characters expands `φ(q) C(q, a)` over the characters.
  have horth : (q.totient : ℂ) * mertensProgressionConstant q a = ∑ χ : DirichletCharacter ℂ q,
      χ a⁻¹ * ∑ b : ZMod q, χ b * mertensProgressionConstant q b := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, sum_char_inv_mul_char_eq ℂ ha]
    simp
  -- The principal character gives the sum of the constants over the reduced classes.
  have hone : ∑ b : ZMod q, (1 : DirichletCharacter ℂ q) b * mertensProgressionConstant q b =
      -Real.eulerMascheroniConstant - ∑ p ∈ q.primeFactors, Real.log p / (p - 1) := by
    calc
      _ = ((∑ b : ZMod q with IsUnit b, mertensProgressionConstant q b : ℝ) : ℂ) := by
        rw [sum_filter, ofReal_sum]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases hb : IsUnit b
        · simp [MulChar.one_apply hb, hb]
        · simp [MulChar.map_nonunit _ hb, hb]
      _ = _ := by rw [sum_mertensProgressionConstant, ofReal_sub, ofReal_neg]
  have hainv : IsUnit a⁻¹ := .of_mul_eq_one a ((ZMod.inv_mul_eq_one_of_isUnit ha a).2 rfl)
  rw [← sum_erase_add _ _ (mem_univ 1), MulChar.one_apply hainv, one_mul, hone,
    sum_congr rfl fun χ hχ ↦ by
      rw [sum_mul_mertensProgressionConstant (ne_of_mem_erase hχ)]] at horth
  rw [← inv_mul_cancel_left₀ hφ (mertensProgressionConstant q a : ℂ), horth]
  simp only [mul_neg, sum_neg_distrib]
  push_cast
  ring

end Chebyshev
