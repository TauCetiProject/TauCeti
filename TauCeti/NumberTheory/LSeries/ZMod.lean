/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LSeries.ZMod
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.LSeries.HurwitzZeta.Values
import TauCeti.NumberTheory.ZetaValues

/-!
# Values at positive integers of the series of a periodic function

For a function `Φ` on `ZMod N` and a natural number `k ≥ 2`, the absolutely convergent series
`∑_{n ∈ ℤ} Φ(n) n⁻ᵏ` (whose term at `n = 0` is `0`) has the value
`-(2πi)ᵏ / (k! N) ∑_{j mod N} 𝓕Φ(j) Bₖ(j / N)`,
where `𝓕Φ` is the discrete Fourier transform of `Φ`, `Bₖ` is the `k`-th Bernoulli polynomial and
`j` is read as its representative in `[0, N)`. So up to the factor `(2πi)ᵏ` the value is a
combination of the values of `𝓕Φ` with rational coefficients depending only on `N` and `k`.

These sums are the constant terms of the Eisenstein series of level `N` at the cusps. The formula
shows that they have bounded denominators: if `Φ` takes values in a subring `R ⊆ ℂ` containing the
`N`-th roots of unity, then a positive integer `D` depending only on `N` and `k` makes
`D (2πi)⁻ᵏ ∑_{n ∈ ℤ} Φ(n) n⁻ᵏ` an element of `R`.

The proof expands `Φ` by Fourier inversion into the additive characters `n ↦ e^{2πi j n / N}`
and sums each against `n⁻ᵏ` by the Fourier series of the periodized Bernoulli polynomial,
Mathlib's `hasSum_one_div_pow_mul_fourier_mul_bernoulliFun`, as in the special case of Dirichlet
characters, `DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli`.

The same values are values of `L`-functions at the negative integer `1 - k`: with
`Ψ(j) = 𝓕Φ(-j) = ∑_{r mod N} Φ(r) e^{2πi r j / N}`,
`∑_{n ∈ ℤ} Φ(n) n⁻ᵏ = (-2πi)ᵏ / ((k-1)! Nᵏ) L(Ψ, 1 - k)`. This is the form in which the constant
terms of Eisenstein series are partial zeta values `L(δ_a, 1 - k) = ∑_{n ≡ a mod N} n^(k-1)`
(continued analytically), where `δ_a` is the indicator function of `a`.

## Main results

* `ZMod.hasSum_mul_zpow_neg_bernoulli`: the value of `∑_{n ∈ ℤ} Φ(n) n⁻ᵏ`.
* `ZMod.hasSum_mul_zpow_neg_LFunction`: the same value as an `L`-value at `1 - k`.
* `ZMod.exists_natCast_mul_tsum_div_mem`: the bounded denominators of these values.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 4.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- The normalizing factor `(-1)ᵏ (k-1)! Nᵏ / (2πi)ᵏ` cancels the factor
`(-2πi)ᵏ / ((k-1)! Nᵏ)` of `ZMod.hasSum_mul_zpow_neg_LFunction`. -/
lemma neg_one_pow_mul_factorial_mul_pow_div_mul_eq_one {N : ℕ} [NeZero N] (k : ℕ) :
    (-1) ^ k * (k - 1).factorial * (N : ℂ) ^ k / (2 * π * I) ^ k *
      ((-2 * π * I) ^ k / ((k - 1).factorial * N ^ k)) = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hs : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [show (-2 * π * I : ℂ) = -(2 * π * I) by ring, neg_pow (2 * π * I : ℂ)]
  field_simp
  rw [hs, one_mul, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

end TauCeti

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- **The series of a periodic function against `n⁻ᵏ`.** For `Φ : ZMod N → ℂ` and `k ≥ 2`,
`∑_{n ∈ ℤ} Φ(n) n⁻ᵏ = -(2πi)ᵏ / (k! N) ∑_{j mod N} 𝓕Φ(j) Bₖ(j / N)`, where `𝓕Φ` is the discrete
Fourier transform, `Bₖ` the `k`-th Bernoulli polynomial, and `j` runs over the representatives
`0 ≤ j < N`. -/
theorem hasSum_mul_zpow_neg_bernoulli (Φ : ZMod N → ℂ) {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℤ ↦ Φ n * (n : ℂ) ^ (-(k : ℤ)))
      (-(2 * π * I) ^ k / (k.factorial * N) *
        ∑ j : ZMod N, 𝓕 Φ j * (((Polynomial.bernoulli k).eval ((j.val : ℚ) / N) : ℚ) : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- Fourier inversion expands `Φ` into the additive characters
  have hinv (n : ℤ) : Φ n = (N : ℂ)⁻¹ * ∑ j : ZMod N, 𝓕 Φ j * stdAddChar (j * (n : ZMod N)) := by
    conv_lhs => rw [← dft.symm_apply_apply Φ]
    rw [invDFT_apply, smul_eq_mul]
    simp only [smul_eq_mul, mul_comm (stdAddChar _)]
  -- the Bernoulli function at a rational point is the rational value of the polynomial
  have hB (j : ZMod N) : (bernoulliFun k (j.val / (N : ℝ)) : ℂ) =
      (((Polynomial.bernoulli k).eval ((j.val : ℚ) / N) : ℚ) : ℂ) := by
    rw [← Rat.cast_natCast j.val, ← Rat.cast_natCast N, ← Rat.cast_div,
      TauCeti.bernoulliFun_ratCast]
    simp
  have hs (j : ZMod N) :=
    (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hk (val_div_natCast_mem_Icc j)).mul_left
      ((N : ℂ)⁻¹ * 𝓕 Φ j)
  convert hasSum_sum (s := Finset.univ) fun j _ ↦ hs j using 1
  · ext n
    rw [hinv n, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourier_val_div_eq_stdAddChar, zpow_neg, zpow_natCast, one_div]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB]
    field_simp

/-- The `L`-function of `ZMod N`-periodic functions is linear in the function: scalars pull
out. -/
lemma LFunction_const_mul (c : ℂ) (Φ : ZMod N → ℂ) (s : ℂ) :
    LFunction (fun j ↦ c * Φ j) s = c * LFunction Φ s := by
  simp only [LFunction, Finset.mul_sum]
  congr with j
  ring

/-- The Bernoulli polynomial at `r(-j) / N`, where `r(-j) ∈ {1, …, N}` is the representative of
`-j` used by `LFunction_neg_nat`, is `(-1)ᵏ Bₖ(j / N)` with `0 ≤ j < N`, by
`Bₖ(1 - x) = (-1)ᵏ Bₖ(x)`. -/
private lemma bernoulli_eval_rep_neg (k : ℕ) (j : ZMod N) :
    ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval
      (((if -j = 0 then N else (-j).val : ℕ) : ℂ) / N) =
        (-1) ^ k * (((Polynomial.bernoulli k).eval ((j.val : ℚ) / N) : ℚ) : ℂ) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ((if -j = 0 then N else (-j).val : ℕ) : ℚ) / N = 1 - j.val / N := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hNq]
    · simp only [neg_eq_zero, hj, ↓reduceIte, ZMod.neg_val, Nat.cast_sub (ZMod.val_lt j).le]
      field_simp
  have h' : (((if -j = 0 then N else (-j).val : ℕ) : ℂ) / N) =
      algebraMap ℚ ℂ (((if -j = 0 then N else (-j).val : ℕ) : ℚ) / N) := by
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
  rw [h', Polynomial.eval_map, Polynomial.eval₂_at_apply, h, Polynomial.bernoulli_eval_one_sub]
  simp

/-- **The series of a periodic function against `n⁻ᵏ` as an `L`-value at `1 - k`.** For
`Φ : ZMod N → ℂ` and `k ≥ 2`,
`∑_{n ∈ ℤ} Φ(n) n⁻ᵏ = (-2πi)ᵏ / ((k-1)! Nᵏ) L(Ψ, 1 - k)`, where
`Ψ(j) = 𝓕Φ(-j) = ∑_{r mod N} Φ(r) e^{2πi r j / N}` and `L(Ψ, s)` is the continuation of
`∑_{n ≥ 1} Ψ(n) n⁻ˢ`. At `N = 1`, `Φ = 1` and `k = 4` this is `2 ζ(4) = (2π)⁴ / 6 · ζ(-3)`. -/
theorem hasSum_mul_zpow_neg_LFunction (Φ : ZMod N → ℂ) {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℤ ↦ Φ n * (n : ℂ) ^ (-(k : ℤ)))
      ((-2 * π * I) ^ k / ((k - 1).factorial * N ^ k) *
        LFunction (fun j ↦ 𝓕 Φ (-j)) (1 - k)) := by
  rw [eq_inv_of_mul_eq_one_right (TauCeti.neg_one_pow_mul_factorial_mul_pow_div_mul_eq_one k)]
  convert hasSum_mul_zpow_neg_bernoulli Φ hk using 1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [show (1 : ℂ) - ((m + 1 : ℕ) : ℂ) = -(m : ℂ) by push_cast; ring, LFunction_neg_nat,
    ← Equiv.sum_comp (Equiv.neg (ZMod N))]
  simp only [Equiv.neg_apply, neg_neg, bernoulli_eval_rep_neg]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Bounded denominators.** If a subring `R ⊆ ℂ` contains the `N`-th roots of unity, then for
`k ≥ 2` there is a positive integer `D`, depending only on `N` and `k`, such that
`D (2πi)⁻ᵏ ∑_{n ∈ ℤ} Φ(n) n⁻ᵏ ∈ R` for every `R`-valued function `Φ` on `ZMod N`. -/
theorem exists_natCast_mul_tsum_div_mem {R : Subring ℂ} (hR : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ R)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ Φ : ZMod N → ℂ, (∀ j, Φ j ∈ R) →
      D * (∑' n : ℤ, Φ n * (n : ℂ) ^ (-(k : ℤ))) / (2 * π * I) ^ k ∈ R := by
  -- the rational coefficients of the values of `𝓕Φ`, and their common denominator
  set ρ : ZMod N → ℚ := fun j ↦
    -(Polynomial.bernoulli k).eval ((j.val : ℚ) / N) / (k.factorial * N)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) ρ
  refine ⟨(b : ℤ).natAbs, Int.natAbs_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b),
    fun Φ hΦ ↦ ?_⟩
  rw [(hasSum_mul_zpow_neg_bernoulli Φ hk).tsum_eq, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div]
  refine R.sum_mem fun j _ ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ((b : ℤ).natAbs : ℚ) * ρ j = m := by
    obtain ⟨m, hm⟩ := hb j
    refine ⟨(b : ℤ).sign * m, ?_⟩
    rw [Int.cast_mul, ← eq_intCast (algebraMap ℤ ℚ) m, hm, zsmul_eq_mul, ← mul_assoc,
      ← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]
  convert R.mul_mem (dft_apply_mem hR hΦ j) (intCast_mem R m) using 1
  rw [← Rat.cast_intCast (α := ℂ), ← hm]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  simp only [ρ]
  push_cast
  field_simp

end ZMod
