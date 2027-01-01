/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.NumberTheory.Bernoulli.Polynomials
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The coefficients in the expansion of `[zⁿ] (1 - z) ^ (-α)`

By Flajolet–Sedgewick, Theorem VI.1, the Taylor coefficients of `(1 - z) ^ (-α)` have the
asymptotic expansion

`[zⁿ] (1 - z) ^ (-α) ∼ n ^ (α - 1) / Γ(α) * ∑ k, eₖ(α) n ^ (-k)`.

This file defines the numbers `eₖ(α)` and proves their algebraic properties. The definition is
through the logarithm: `∑ k, eₖ(α) w ^ k = exp (∑ j, dⱼ(α) w ^ j)`, where `d₀(α) = 0` and

`dⱼ(α) = (-1) ^ (j + 1) * (Bⱼ₊₁(α) - Bⱼ₊₁(1)) / (j (j + 1))` for `j ≥ 1`,

with the Bernoulli polynomials `Bⱼ`, are the coefficients in the expansion in powers of `1 / n` of
`log Γ(n + α) - log Γ(n + 1) - (α - 1) log n`. That expansion is not part of this file; the
expansion of `[zⁿ] (1 - z) ^ (-α)` with the coefficients `eₖ(α)` is proved in
`TauCeti.Analysis.Complex.SingularityAnalysis.RingChoose.Expansion`.

Everything rests on the difference equation of the Bernoulli polynomials. It says that
`∑ j, dⱼ(α + 1) w ^ j = ∑ j, dⱼ(α) w ^ j + log (1 + α w)`, so that
`∑ k, eₖ(α + 1) w ^ k = (1 + α w) * ∑ k, eₖ(α) w ^ k`. At a natural number `α = m ≥ 1` the series
is therefore the polynomial `∏ i < m, (1 + i w)`, of degree less than `m`, and `eₖ(m) = 0` for
`m ≤ k`. As `eₖ` is a polynomial in `α`, it is divisible by `α (α - 1) ⋯ (α - k)` for `k ≥ 1`.

The parameter `α` lies in any field of characteristic zero.

## Main definitions

* `TauCeti.gammaRatioLogCoeff α j`: the number `dⱼ(α)`.
* `TauCeti.standardScaleCoeff α k`: the number `eₖ(α)`.

## Main results

* `TauCeti.gammaRatioLogCoeff_add_one`: `dⱼ(α + 1) = dⱼ(α) + (-1) ^ (j + 1) * α ^ j / j`.
* `TauCeti.standardScaleCoeff_add_one`: `eₖ₊₁(α + 1) = eₖ₊₁(α) + α * eₖ(α)`.
* `TauCeti.mk_standardScaleCoeff_natCast`: `∑ k, eₖ(m) w ^ k = ∏ i < m, (1 + i w)`.
* `TauCeti.standardScaleCoeff_natCast_eq_zero`: `eₖ(m) = 0` for natural numbers `m ≤ k`, `k ≠ 0`;
  in particular `eₖ(0) = eₖ(1) = 0` for `k ≠ 0` (`TauCeti.standardScaleCoeff_zero_left`,
  `TauCeti.standardScaleCoeff_one_left`).
* `TauCeti.succ_mul_standardScaleCoeff_succ`: the recurrence
  `(k + 1) eₖ₊₁ = ∑ i + j = k, (i + 1) dᵢ₊₁ eⱼ`.
* `TauCeti.exists_aeval_eq_standardScaleCoeff`: `eₖ` is a polynomial in `α` with rational
  coefficients, of degree at most `2 k`, and divisible by `α (α - 1) ⋯ (α - k)` for `k ≥ 1`.
* `TauCeti.subst_mk_standardScaleCoeff`: the functional equation
  `E(w / (1 + w)) = (1 + w) ^ (-α) (1 + α w) E(w)` of `E(w) = ∑ k, eₖ(α) w ^ k`. Both sides have
  coefficients polynomial in `α`, and at `α = m` it follows from the product formula, so it holds
  for every `α`.
* `TauCeti.sum_standardScaleCoeff_mul_ringChoose`: the coefficient form of the functional equation
  after multiplication by `(1 + w) ^ α`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.1, p. 381.
* NIST Digital Library of Mathematical Functions, 5.11.8, 5.11.13 and 5.11.15.
-/

public section

open Finset Polynomial PowerSeries

namespace TauCeti

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The coefficients `dⱼ(α) = (-1) ^ (j + 1) * (Bⱼ₊₁(α) - Bⱼ₊₁(1)) / (j (j + 1))` for `j ≥ 1`, and
`d₀(α) = 0`, of the expansion of `log Γ(n + α) - log Γ(n + 1) - (α - 1) log n` in powers of
`1 / n`. Here `Bⱼ` is the `j`-th Bernoulli polynomial. -/
noncomputable def gammaRatioLogCoeff (α : K) (j : ℕ) : K :=
  if j = 0 then 0 else
    (-1) ^ (j + 1) * (aeval α (Polynomial.bernoulli (j + 1)) -
      aeval (1 : K) (Polynomial.bernoulli (j + 1))) / (j * (j + 1))

/-- The coefficient `eₖ(α)` of `n ^ (-k)` in the expansion of `[zⁿ] (1 - z) ^ (-α)` relative to
`n ^ (α - 1) / Γ(α)`: the `k`-th coefficient of `exp (∑ j, dⱼ(α) w ^ j)`, where `dⱼ(α)` is
`TauCeti.gammaRatioLogCoeff α j`. -/
noncomputable def standardScaleCoeff (α : K) (k : ℕ) : K :=
  PowerSeries.coeff k ((PowerSeries.exp K).subst (PowerSeries.mk (gammaRatioLogCoeff α)))

/-! ### The logarithmic coefficients -/

@[simp]
theorem gammaRatioLogCoeff_zero_right (α : K) : gammaRatioLogCoeff α 0 = 0 := by
  simp [gammaRatioLogCoeff]

/-- The defining formula of `dⱼ(α)`, which at `j = 0` reads `0 = 0` because of the division by
zero. -/
theorem gammaRatioLogCoeff_eq (α : K) (j : ℕ) :
    gammaRatioLogCoeff α j = (-1) ^ (j + 1) * (aeval α (Polynomial.bernoulli (j + 1)) -
      aeval (1 : K) (Polynomial.bernoulli (j + 1))) / (j * (j + 1)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [gammaRatioLogCoeff, ite_eq_right hj]

@[simp]
theorem gammaRatioLogCoeff_one_left (j : ℕ) : gammaRatioLogCoeff (1 : K) j = 0 := by
  simp [gammaRatioLogCoeff_eq]

/-- **The difference equation of the logarithmic coefficients**:
`dⱼ(α + 1) = dⱼ(α) + (-1) ^ (j + 1) * α ^ j / j`. The increment is the coefficient of `w ^ j` in
`log (1 + α w)`. -/
theorem gammaRatioLogCoeff_add_one (α : K) (j : ℕ) :
    gammaRatioLogCoeff (α + 1) j = gammaRatioLogCoeff α j + (-1) ^ (j + 1) * α ^ j / j := by
  have : CharZero K := algebraRat.charZero K
  have hj1 : (j : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  rw [gammaRatioLogCoeff_eq, gammaRatioLogCoeff_eq, add_comm α, aeval_bernoulli_one_add,
    Nat.add_sub_cancel, Nat.cast_add_one]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hj0 : (j : K) ≠ 0 := Nat.cast_ne_zero.2 hj
    field_simp
    ring

/-- `d₁(α) = α (α - 1) / 2`. -/
theorem gammaRatioLogCoeff_one_right (α : K) : gammaRatioLogCoeff α 1 = α * (α - 1) / 2 := by
  rw [gammaRatioLogCoeff_eq, one_add_one_eq_two, Polynomial.bernoulli_two]
  simp
  ring

@[simp]
theorem gammaRatioLogCoeff_zero_left (j : ℕ) : gammaRatioLogCoeff (0 : K) j = 0 := by
  have h := gammaRatioLogCoeff_add_one (0 : K) j
  rw [zero_add, gammaRatioLogCoeff_one_left] at h
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simpa [hj] using h.symm

/-- `dⱼ` is a polynomial in `α` with rational coefficients, of degree at most `j + 1`. -/
theorem exists_aeval_eq_gammaRatioLogCoeff (j : ℕ) :
    ∃ P : ℚ[X], P.natDegree ≤ j + 1 ∧ ∀ α : K, gammaRatioLogCoeff α j = aeval α P := by
  refine ⟨Polynomial.C ((-1) ^ (j + 1) / (j * (j + 1)) : ℚ) * (Polynomial.bernoulli (j + 1) -
    Polynomial.C ((Polynomial.bernoulli (j + 1)).eval 1)), ?_, fun α ↦ ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_sub_C, Polynomial.natDegree_bernoulli]
  · have h1 : aeval (1 : K) (Polynomial.bernoulli (j + 1)) =
        algebraMap ℚ K ((Polynomial.bernoulli (j + 1)).eval 1) := by
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval, map_one]
    rw [gammaRatioLogCoeff_eq, h1, map_mul, map_sub, aeval_C, aeval_C]
    simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_add, map_natCast]
    ring

/-! ### The coefficients of the standard scale -/

private theorem constantCoeff_mk_gammaRatioLogCoeff (α : K) :
    PowerSeries.constantCoeff (PowerSeries.mk (gammaRatioLogCoeff α)) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem hasSubst_mk_gammaRatioLogCoeff (α : K) :
    HasSubst (PowerSeries.mk (gammaRatioLogCoeff α)) :=
  .of_constantCoeff_zero' (constantCoeff_mk_gammaRatioLogCoeff α)

/-- The generating function of the coefficients: `∑ k, eₖ(α) w ^ k = exp (∑ j, dⱼ(α) w ^ j)`. -/
theorem mk_standardScaleCoeff (α : K) : PowerSeries.mk (standardScaleCoeff α) =
    (PowerSeries.exp K).subst (PowerSeries.mk (gammaRatioLogCoeff α)) := by
  ext k
  rw [PowerSeries.coeff_mk, standardScaleCoeff]

@[simp]
theorem standardScaleCoeff_zero_right (α : K) : standardScaleCoeff α 0 = 1 := by
  rw [standardScaleCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_subst_exp (constantCoeff_mk_gammaRatioLogCoeff α)]

/-- **The difference equation in generating form**:
`∑ k, eₖ(α + 1) w ^ k = (1 + α w) * ∑ k, eₖ(α) w ^ k`. -/
theorem mk_standardScaleCoeff_add_one (α : K) : PowerSeries.mk (standardScaleCoeff (α + 1)) =
    (1 + PowerSeries.C α * PowerSeries.X) * PowerSeries.mk (standardScaleCoeff α) := by
  have hlog : PowerSeries.mk (gammaRatioLogCoeff (α + 1)) =
      rescale α (log K) + PowerSeries.mk (gammaRatioLogCoeff α) := by
    ext j
    rw [PowerSeries.coeff_mk, gammaRatioLogCoeff_add_one, map_add, coeff_rescale,
      PowerSeries.coeff_mk, coeff_log_eq_neg_one_pow_div]
    ring
  have hsubst : HasSubst (rescale α (log K)) := .of_constantCoeff_zero' (by simp)
  rw [mk_standardScaleCoeff, mk_standardScaleCoeff, hlog,
    subst_exp_add hsubst (hasSubst_mk_gammaRatioLogCoeff α)]
  congr 1
  rw [← logOf_one_add_X, ← logOf_rescale α (by simp), subst_exp_logOf (by simp)]
  simp

/-- **The difference equation of the coefficients**: `eₖ₊₁(α + 1) = eₖ₊₁(α) + α * eₖ(α)`. -/
theorem standardScaleCoeff_add_one (α : K) (k : ℕ) :
    standardScaleCoeff (α + 1) (k + 1) =
      standardScaleCoeff α (k + 1) + α * standardScaleCoeff α k := by
  simpa [add_mul, mul_assoc, PowerSeries.coeff_succ_X_mul] using
    congrArg (PowerSeries.coeff (k + 1)) (mk_standardScaleCoeff_add_one α)

/-- `eₖ(0) = 0` for `k ≠ 0`. -/
@[simp]
theorem standardScaleCoeff_zero_left {k : ℕ} (hk : k ≠ 0) : standardScaleCoeff (0 : K) k = 0 := by
  have h : PowerSeries.mk (gammaRatioLogCoeff (0 : K)) = 0 := by ext; simp
  rw [standardScaleCoeff, h, subst_zero_eq_C_constantCoeff]
  simp [hk]

/-- At a natural number `m` the generating function is a polynomial:
`∑ k, eₖ(m) w ^ k = ∏ i < m, (1 + i w)`. -/
theorem mk_standardScaleCoeff_natCast (m : ℕ) : PowerSeries.mk (standardScaleCoeff (m : K)) =
    ∏ i ∈ range m, (1 + PowerSeries.C (i : K) * PowerSeries.X) := by
  induction m with
  | zero =>
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [standardScaleCoeff_zero_left hk, PowerSeries.coeff_one, hk]
  | succ m ih => rw [Nat.cast_succ, mk_standardScaleCoeff_add_one, ih, prod_range_succ, mul_comm]

/-- `eₖ(m) = 0` for `k ≠ 0` and every natural number `m ≤ k`. -/
theorem standardScaleCoeff_natCast_eq_zero {m k : ℕ} (hk : k ≠ 0) (hmk : m ≤ k) :
    standardScaleCoeff (m : K) k = 0 := by
  induction m generalizing k with
  | zero => simpa using standardScaleCoeff_zero_left (K := K) hk
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.cast_succ, standardScaleCoeff_add_one, ih hk (by omega), zero_add]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [show m = 0 by omega]
    · rw [ih hk0 (by omega), mul_zero]

/-- `eₖ(1) = 0` for `k ≠ 0`. -/
@[simp]
theorem standardScaleCoeff_one_left {k : ℕ} (hk : k ≠ 0) : standardScaleCoeff (1 : K) k = 0 := by
  simpa using standardScaleCoeff_natCast_eq_zero (K := K) (m := 1) hk (by omega)

/-- **The recurrence in the index**: `(k + 1) eₖ₊₁ = ∑ i + j = k, (i + 1) dᵢ₊₁ eⱼ`. It is the
differential equation `E' = D' E` of `E = exp D`. -/
theorem succ_mul_standardScaleCoeff_succ (α : K) (k : ℕ) :
    (k + 1) * standardScaleCoeff α (k + 1) = ∑ p ∈ antidiagonal k,
      (p.1 + 1) * gammaRatioLogCoeff α (p.1 + 1) * standardScaleCoeff α p.2 := by
  have h := congrArg (PowerSeries.coeff k)
    (derivative_subst_exp (A := K) (hasSubst_mk_gammaRatioLogCoeff α))
  rw [← mk_standardScaleCoeff, PowerSeries.coeff_mul] at h
  simpa [PowerSeries.coeff_derivative, mul_comm] using h

/-- `e₁(α) = α (α - 1) / 2`. -/
theorem standardScaleCoeff_one_right (α : K) : standardScaleCoeff α 1 = α * (α - 1) / 2 := by
  simpa [gammaRatioLogCoeff_one_right] using succ_mul_standardScaleCoeff_succ α 0

private theorem exists_natDegree_le_aeval_eq_standardScaleCoeff (k : ℕ) :
    ∃ P : ℚ[X], P.natDegree ≤ 2 * k ∧ ∀ α : K, standardScaleCoeff α k = aeval α P := by
  have : CharZero K := algebraRat.charZero K
  choose Q hQdeg hQ using exists_aeval_eq_gammaRatioLogCoeff (K := K)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain _ | k := k
    · exact ⟨1, by simp, by simp⟩
    choose! P hPdeg hP using ih
    refine ⟨Polynomial.C ((k + 1 : ℚ)⁻¹) * ∑ p ∈ antidiagonal k,
      Polynomial.C (p.1 + 1 : ℚ) * Q (p.1 + 1) * P p.2, ?_, fun α ↦ ?_⟩
    · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun p hp ↦ ?_)
      have hp' := mem_antidiagonal.1 hp
      have h1 := (natDegree_C_mul_le (p.1 + 1 : ℚ) (Q (p.1 + 1))).trans (hQdeg (p.1 + 1))
      exact natDegree_mul_le.trans ((add_le_add h1 (hPdeg p.2 (by omega))).trans (by omega))
    · have hk : (k + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero k
      rw [← mul_right_inj' hk, succ_mul_standardScaleCoeff_succ]
      simp only [map_mul, map_sum, aeval_C, map_inv₀, map_add, map_natCast, map_one,
        mul_inv_cancel_left₀ hk]
      exact sum_congr rfl fun p hp ↦ by
        rw [hQ, hP p.2 (by have := mem_antidiagonal.1 hp; omega)]

/-- **The coefficients of the standard scale are polynomials in `α`** (Flajolet–Sedgewick,
Theorem VI.1 and its footnote): `eₖ` is a polynomial with rational coefficients, of degree at most
`2 k`, and for `k ≠ 0` it is divisible by `α (α - 1) ⋯ (α - k)`. At `k = 0` there is no
divisibility, since `e₀ = 1`. -/
theorem exists_aeval_eq_standardScaleCoeff (k : ℕ) :
    ∃ P : ℚ[X], P.natDegree ≤ 2 * k ∧ (k ≠ 0 → descPochhammer ℚ (k + 1) ∣ P) ∧
      ∀ α : K, standardScaleCoeff α k = aeval α P := by
  obtain ⟨P, hdeg, hP⟩ := exists_natDegree_le_aeval_eq_standardScaleCoeff (K := K) k
  refine ⟨P, hdeg, fun hk ↦ ?_, hP⟩
  rw [descPochhammer_eq_prod_range]
  refine prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) fun m hm ↦ ?_
  · simpa using pairwise_coprime_X_sub_C (K := ℚ) Nat.cast_injective hij
  · rw [← Polynomial.C_eq_natCast, dvd_iff_isRoot, IsRoot.def]
    refine (algebraMap ℚ K).injective ?_
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ← hP, map_natCast, map_zero]
    exact standardScaleCoeff_natCast_eq_zero hk (Nat.lt_succ_iff.1 (mem_range.1 hm))

/-- `eₖ` as a polynomial over the field of `α`: it has degree at most `2 k`, and for `k ≥ 1` it is
divisible by `α (α - 1) ⋯ (α - k)`. The coefficients are rational, by
`TauCeti.exists_aeval_eq_standardScaleCoeff`. -/
theorem standardScaleCoeff_polynomial (k : ℕ) :
    ∃ P : K[X], P.natDegree ≤ 2 * k ∧ (1 ≤ k → descPochhammer K (k + 1) ∣ P) ∧
      ∀ α : K, standardScaleCoeff α k = P.eval α := by
  obtain ⟨P, hdeg, hdvd, hP⟩ := exists_aeval_eq_standardScaleCoeff (K := K) k
  refine ⟨P.map (algebraMap ℚ K), natDegree_map_le.trans hdeg, fun hk ↦ ?_, fun α ↦ ?_⟩
  · rw [← descPochhammer_map (algebraMap ℚ K)]
    exact Polynomial.map_dvd _ (hdvd (by omega))
  · rw [hP, eval_map_algebraMap]

/-! ### The functional equation -/

section FunctionalEquation

variable [CharZero K]

/-- The functional equation `TauCeti.subst_mk_standardScaleCoeff` at a natural number `m`, where
`∑ k, eₖ(m) w ^ k = ∏ i < m, (1 + i w)`. -/
private theorem subst_mk_standardScaleCoeff_natCast (m : ℕ) :
    (PowerSeries.mk (standardScaleCoeff (m : K))).subst
        (PowerSeries.X * binomialSeries K (-1 : K)) =
      binomialSeries K (-(m : K)) * (1 + PowerSeries.C (m : K) * PowerSeries.X) *
        PowerSeries.mk (standardScaleCoeff (m : K)) := by
  set J := binomialSeries K (-1 : K)
  have hJ : J * (1 + PowerSeries.X) = 1 := by
    simpa using binomialSeries_neg_mul (A := K) (1 : K)
  rw [mk_standardScaleCoeff_natCast, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp)),
    map_prod]
  simp only [map_natCast, map_add, map_one, map_mul, substAlgHom_X]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ, ih]
    have hB : binomialSeries K (-((m + 1 : ℕ) : K)) = binomialSeries K (-(m : K)) * J := by
      rw [← binomialSeries_add]; congr 1; push_cast; ring
    rw [hB]
    push_cast
    linear_combination (-(binomialSeries K (-(m : K)) * (1 + (m : K⟦X⟧) * PowerSeries.X) *
      ∏ i ∈ range m, (1 + (i : K⟦X⟧) * PowerSeries.X))) * hJ

/-- **The functional equation of the coefficients**: as formal power series,
`∑ k, eₖ(α) (w / (1 + w)) ^ k = (1 + w) ^ (-α) (1 + α w) ∑ k, eₖ(α) w ^ k`, where
`(1 + w) ^ (-α)` is `PowerSeries.binomialSeries K (-α)`, and `w / (1 + w)` is
`w * (1 + w) ^ (-1)`. At `w = 1 / n`, where `w / (1 + w) = 1 / (n + 1)`, it is the counterpart of
the recurrence `Ring.choose (α + n) (n + 1) = Ring.choose (α + n - 1) n (α + n) / (n + 1)`. -/
theorem subst_mk_standardScaleCoeff (α : K) :
    (PowerSeries.mk (standardScaleCoeff α)).subst (PowerSeries.X * binomialSeries K (-1 : K)) =
      binomialSeries K (-α) * (1 + PowerSeries.C α * PowerSeries.X) *
        PowerSeries.mk (standardScaleCoeff α) := by
  choose P _ _ hP using fun k ↦ exists_aeval_eq_standardScaleCoeff (K := K) k
  -- The same identity with the generic parameter `Polynomial.X`, over `ℚ[X]`.
  set Δ : PowerSeries ℚ[X] :=
    (PowerSeries.mk P).subst (PowerSeries.X * binomialSeries ℚ[X] (-1 : ℚ[X])) -
      binomialSeries ℚ[X] (-Polynomial.X : ℚ[X]) *
        (1 + PowerSeries.C (Polynomial.X : ℚ[X]) * PowerSeries.X) * PowerSeries.mk P
  have hmap (β : K) : PowerSeries.map (aeval β).toRingHom Δ =
      (PowerSeries.mk (standardScaleCoeff β)).subst (PowerSeries.X * binomialSeries K (-1 : K)) -
        binomialSeries K (-β) * (1 + PowerSeries.C β * PowerSeries.X) *
          PowerSeries.mk (standardScaleCoeff β) := by
    have hE : PowerSeries.map (aeval β).toRingHom (PowerSeries.mk P) =
        PowerSeries.mk (standardScaleCoeff β) := by
      ext n; simp [hP]
    have hsubst : PowerSeries.map (aeval β).toRingHom
        ((PowerSeries.mk P).subst (PowerSeries.X * binomialSeries ℚ[X] (-1 : ℚ[X]))) =
        (PowerSeries.map (aeval β).toRingHom (PowerSeries.mk P)).subst
          (PowerSeries.map (aeval β).toRingHom (PowerSeries.X * binomialSeries ℚ[X] (-1 : ℚ[X]))) :=
      PowerSeries.map_subst (.of_constantCoeff_zero' (by simp)) _
    simp only [Δ, map_sub, map_mul, hsubst, map_binomialSeries, hE, map_add, map_one,
      PowerSeries.map_X, PowerSeries.map_C, map_neg]
    simp
  have hΔ : Δ = 0 := by
    refine PowerSeries.ext fun k ↦ ?_
    rw [map_zero]
    refine Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem Nat.cast_injective fun m : ℕ ↦ ?_)
    have h := congrArg (PowerSeries.coeff k) (hmap (m : K))
    rw [subst_mk_standardScaleCoeff_natCast, sub_self, map_zero, PowerSeries.coeff_map] at h
    refine (algebraMap ℚ K).injective ?_
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, map_natCast, map_zero]
    exact h
  have h := hmap α
  rw [hΔ, map_zero] at h
  exact sub_eq_zero.1 h.symm

end FunctionalEquation

variable {L : Type*} [Field L] [CharZero L]

/-- The coefficient identity for shifting the argument from `n` to `n + 1` in the
standard scale. The left hand side is the coefficient of `w ^ m` in
`(1 + w) ^ α E(α, w / (1 + w))`, where `E(α, w) = ∑ k, standardScaleCoeff α k * w ^ k`. -/
theorem sum_standardScaleCoeff_mul_ringChoose (α : L) (m : ℕ) :
    (∑ p ∈ antidiagonal m, standardScaleCoeff α p.1 * Ring.choose (α - p.1) p.2) =
      standardScaleCoeff (α + 1) m := by
  have h : binomialSeries L α * (PowerSeries.mk (standardScaleCoeff α)).subst
      (PowerSeries.X * binomialSeries L (-1 : L)) =
      PowerSeries.mk (standardScaleCoeff (α + 1)) := by
    rw [subst_mk_standardScaleCoeff, ← mul_assoc, ← mul_assoc, binomialSeries_mul_neg,
      one_mul, mk_standardScaleCoeff_add_one]
  have hc := congrArg (PowerSeries.coeff m) h
  rw [coeff_mul_subst_eq_sum_range _ _ (by simp), PowerSeries.coeff_mk] at hc
  rw [← hc, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk ↦ ?_
  -- Combine the binomial factors before extracting the coefficient of degree m - k.
  rw [mul_pow, ← binomialSeries_nsmul, nsmul_eq_mul, mul_neg_one, mul_left_comm,
    ← binomialSeries_add, ← sub_eq_add_neg]
  simp [PowerSeries.coeff_X_pow_mul', Nat.le_of_lt_succ (mem_range.mp hk)]

end TauCeti
