/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, OpenAI Codex
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import TauCeti.FieldTheory.Finite.Irreducible.Count

/-!
# Density and asymptotics of irreducible polynomials over finite fields

Let `N_q(n)` count the monic irreducible polynomials of degree `n` over a field with `q` elements.
For positive `n`, at least one in `2n` of the monic polynomials of degree `n` is irreducible.
The ratio `n N_q(n) / q^n` is within `2 / √(q^n)` of `1`, so it converges to `1` whenever
`q^n` tends to infinity, even if both the field and the degree vary.

The counting input is Gauss's formula and the estimates from
`TauCeti.FieldTheory.Finite.Irreducible.Count`. Compare von zur Gathen and Gerhard,
*Modern Computer Algebra*, 3rd ed., Lemma 14.38 for the density bound when `q^n ≥ 16`.
-/

public section

open Filter
open scoped Topology

namespace Polynomial

/-- Over a finite field with `q` elements, at least one in `2n` of the monic polynomials of positive
degree `n` is irreducible. For an infinite field, `Nat.card K ^ n` is zero. -/
theorem pow_le_two_mul_mul_ncard_monicIrreduciblesOfDegree {K : Type*} [Field K] {n : ℕ}
    (hn : 0 < n) : Nat.card K ^ n ≤ 2 * n * (monicIrreduciblesOfDegree K n).ncard := by
  rcases finite_or_infinite K with hK | hK
  swap
  · simp [Nat.card_eq_zero_of_infinite, hn.ne']
  rcases eq_or_ne n 1 with rfl | hn₁
  · simp [ncard_monicIrreduciblesOfDegree_one]
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  by_cases hn₄ : 4 ≤ n
  · -- For `n ≥ 4`, the error `2q^(n/2)` is at most half of `q^n`.
    have hpow : 4 * Nat.card K ^ (n / 2) ≤ Nat.card K ^ n := calc
      4 * Nat.card K ^ (n / 2) ≤ Nat.card K ^ 2 * Nat.card K ^ (n / 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq 2)
      _ = Nat.card K ^ (2 + n / 2) := (pow_add _ _ _).symm
      _ ≤ Nat.card K ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hlo := pow_sub_two_mul_pow_le_mul_ncard_monicIrreduciblesOfDegree (K := K) n
    have hpow' : (4 : ℤ) * (Nat.card K : ℤ) ^ (n / 2) ≤ (Nat.card K : ℤ) ^ n := by
      exact_mod_cast hpow
    have hlarge : (Nat.card K : ℤ) ^ n ≤
        2 * (n * (monicIrreduciblesOfDegree K n).ncard : ℤ) := by omega
    rw [mul_assoc]
    exact_mod_cast hlarge
  · -- The remaining degrees are prime, so only the degree-one term must be subtracted.
    have hp : n.Prime := by
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
    have h := sum_divisors_mul_ncard_monicIrreduciblesOfDegree (K := K) hn.ne'
    rw [hp.divisors, Finset.sum_pair (by omega), one_mul, ncard_monicIrreduciblesOfDegree_one] at h
    have hsq : 2 * Nat.card K ≤ Nat.card K ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right (Nat.card K) hq
    have hsmall := hsq.trans (Nat.pow_le_pow_right (by omega) hp.two_le)
    rw [mul_assoc]
    omega

/-- The relative error in approximating `n` times the number of monic irreducible polynomials
of degree `n` by `q^n` is at most `2 / √(q^n)`, where `q` is the cardinality of the finite
field. This includes `n = 0`. -/
theorem abs_mul_ncard_monicIrreduciblesOfDegree_div_sub_one_le {K : Type*} [Field K] [Finite K]
    (n : ℕ) :
    |(n : ℝ) * (monicIrreduciblesOfDegree K n).ncard / (Nat.card K : ℝ) ^ n - 1| ≤
      2 / Real.sqrt ((Nat.card K : ℝ) ^ n) := by
  have hq : (1 : ℝ) ≤ Nat.card K := by exact_mod_cast (Finite.one_lt_card (α := K)).le
  have hpos : 0 < (Nat.card K : ℝ) ^ n := pow_pos (zero_lt_one.trans_le hq) _
  have hsqrt : (Nat.card K : ℝ) ^ (n / 2) ≤ Real.sqrt ((Nat.card K : ℝ) ^ n) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact pow_le_pow_right₀ hq (by omega)
  have hlo : (Nat.card K : ℝ) ^ n - 2 * (Nat.card K : ℝ) ^ (n / 2) ≤
      (n : ℝ) * (monicIrreduciblesOfDegree K n).ncard := by
    exact_mod_cast pow_sub_two_mul_pow_le_mul_ncard_monicIrreduciblesOfDegree (K := K) n
  have hhi : (n : ℝ) * (monicIrreduciblesOfDegree K n).ncard ≤ (Nat.card K : ℝ) ^ n := by
    exact_mod_cast mul_ncard_monicIrreduciblesOfDegree_le (K := K) n
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hhi))]
  calc
    _ = ((Nat.card K : ℝ) ^ n - (n : ℝ) * (monicIrreduciblesOfDegree K n).ncard) /
        (Nat.card K : ℝ) ^ n := by rw [sub_div, div_self hpos.ne']
    _ ≤ (2 * Real.sqrt ((Nat.card K : ℝ) ^ n)) / (Nat.card K : ℝ) ^ n :=
      (div_le_div_iff_of_pos_right hpos).mpr (by linarith)
    _ = _ := by
      apply (div_eq_div_iff hpos.ne' (Real.sqrt_pos.2 hpos).ne').2
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hpos.le]

/-- The ratio `n N_q(n) / q^n` tends to `1` along any filter on which `q^n` tends to infinity.
The field and degree may both vary. The divergence hypothesis ensures that the fields are
eventually finite, since `Nat.card` is zero on infinite types. -/
theorem tendsto_mul_ncard_monicIrreduciblesOfDegree_div {ι : Type*} {l : Filter ι}
    (K : ι → Type*) [∀ i, Field (K i)] (n : ι → ℕ)
    (h : Tendsto (fun i ↦ Nat.card (K i) ^ n i) l atTop) :
    Tendsto (fun i ↦ (n i : ℝ) * (monicIrreduciblesOfDegree (K i) (n i)).ncard /
      (Nat.card (K i) : ℝ) ^ n i) l (𝓝 1) := by
  have hreal : Tendsto (fun i ↦ (Nat.card (K i) : ℝ) ^ n i) l atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp h
  have herr : Tendsto (fun i ↦ 2 / Real.sqrt ((Nat.card (K i) : ℝ) ^ n i)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply, Function.comp_apply] using
      (Real.tendsto_sqrt_atTop.comp hreal).inv_tendsto_atTop.const_mul (2 : ℝ)
  have hfinite : ∀ᶠ i in l, 2 ≤ Nat.card (K i) ^ n i := (tendsto_atTop.1 h) 2
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ herr
  filter_upwards [hfinite] with i hi
  have : Finite (K i) := Nat.finite_of_card_ne_zero fun hzero ↦ by
    rw [hzero] at hi
    exact Nat.not_succ_le_self 1 (hi.trans (zero_pow_le_one _))
  simpa only [Real.dist_eq] using abs_mul_ncard_monicIrreduciblesOfDegree_div_sub_one_le
    (K := K i) (n i)

end Polynomial
