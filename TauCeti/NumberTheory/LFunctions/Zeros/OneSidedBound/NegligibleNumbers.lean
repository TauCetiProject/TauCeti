/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData

/-!
# Negligible numbers against the prime-sum length

Let `D` be admissible data with prime-sum length `x`. A family of reals `e : ℕ → ℝ`, nonnegative
at every natural number, is **negligible with exponent `C`**
(`TauCeti.OneSidedBound.AdmissibleData.IsNegligible`) if
`∑_{ℓ ∈ T} e ℓ · log ℓ ≤ x ^ C` for every finite set `T` of primes. Only the values of `e` at
primes enter this bound, but nonnegativity is required at every natural number.

These numbers measure the per-prime losses that must be dominated by the admissible scales. When
the denominators of a regular family of twists are distributed over the primes, the local error
terms at each prime are negligible, so their log-weighted sum over any finite set of primes is
bounded by a fixed power of `x`. Comparing that sum, together with the main local loss, against the
denominator budget is a separate step that uses the scale inequalities of the data; the finite-set
quantifier is what lets several such losses be combined without a convergence hypothesis.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.IsNegligible`: negligible families with a given exponent.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.isNegligible_single`: a family supported at a single natural
  number `ℓ₀` is negligible once its one weighted term fits under `x ^ C`.
* `TauCeti.OneSidedBound.AdmissibleData.IsNegligible.mono_exponent`: a negligible family stays
  negligible when the exponent is increased.
* `TauCeti.OneSidedBound.AdmissibleData.IsNegligible.mono`: a nonnegative family pointwise below (at
  the primes) a negligible one is negligible with the same exponent.
* `TauCeti.OneSidedBound.AdmissibleData.IsNegligible.add`: if `e` and `e'` are negligible with
  exponents `C` and `C'`, then `e + e'` is negligible with exponent `max C C' + 1`.

## Attribution

Adapted from `New.Data.IsNegligible` in `src/New/Determinant/Twist/FitTwists.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the bound
is `D.x ^ C` for the data's length `D.x`; here it is `x ^ C` for the length parameter `x` of
`TauCeti.OneSidedBound.AdmissibleData`.
-/

public section

namespace TauCeti.OneSidedBound

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}

/-- A family of reals `e : ℕ → ℝ`, nonnegative at every natural number, is **negligible with
exponent `C`** for the admissible data `D` of prime-sum length `x` if, over every finite set `T` of
primes, `∑_{ℓ ∈ T} e ℓ · log ℓ ≤ x ^ C`. Only the values of `e` at primes enter the sum bound. -/
structure AdmissibleData.IsNegligible (D : AdmissibleData P vacuumBound x) (C : ℕ) (e : ℕ → ℝ) :
    Prop where
  /-- The numbers `e ℓ` are nonnegative at every natural number `ℓ`. -/
  nonneg (ℓ : ℕ) : 0 ≤ e ℓ
  /-- The sum of `e ℓ · log ℓ` over a finite set of primes is at most `x ^ C`. -/
  sum_mul_log_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∑ ℓ ∈ T, e ℓ * Real.log ℓ ≤ (x : ℝ) ^ C

namespace AdmissibleData

variable {D : AdmissibleData P vacuumBound x}

/-- A family supported at a single natural number `ℓ₀`, with value `a ≥ 0` there, is negligible with
exponent `C` as soon as its only weighted term `a · log ℓ₀` fits under `x ^ C`. When `ℓ₀` is prime
and `a > 0` this is a nondegenerate negligible family. -/
theorem isNegligible_single {C ℓ₀ : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hle : a * Real.log ℓ₀ ≤ (x : ℝ) ^ C) :
    D.IsNegligible C (fun ℓ ↦ if ℓ = ℓ₀ then a else 0) where
  nonneg ℓ := by
    split
    · exact ha
    · exact le_refl 0
  sum_mul_log_le T _ := by
    calc ∑ ℓ ∈ T, (if ℓ = ℓ₀ then a else 0) * Real.log ℓ
        = ∑ ℓ ∈ T, if ℓ = ℓ₀ then a * Real.log ℓ else 0 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [ite_mul, zero_mul]
      _ = if ℓ₀ ∈ T then a * Real.log ℓ₀ else 0 :=
          Finset.sum_ite_eq' T ℓ₀ fun ℓ ↦ a * Real.log ℓ
      _ ≤ (x : ℝ) ^ C := by
          split
          · exact hle
          · positivity

/-- A negligible family stays negligible when the exponent is increased: raising the power of `x`
only relaxes the sum bound, since `1 ≤ x`. -/
theorem IsNegligible.mono_exponent {C C' : ℕ} {e : ℕ → ℝ} (h : D.IsNegligible C e) (hC : C ≤ C') :
    D.IsNegligible C' e where
  nonneg := h.nonneg
  sum_mul_log_le T hT :=
    (h.sum_mul_log_le T hT).trans
      (pow_le_pow_right₀ (by exact_mod_cast D.x_pos) hC)

/-- A nonnegative family pointwise below a negligible one at the primes is itself negligible, with
the same exponent. -/
theorem IsNegligible.mono {C : ℕ} {e e' : ℕ → ℝ} (h : D.IsNegligible C e')
    (hnonneg : ∀ ℓ, 0 ≤ e ℓ) (hle : ∀ ℓ, ℓ.Prime → e ℓ ≤ e' ℓ) :
    D.IsNegligible C e where
  nonneg := hnonneg
  sum_mul_log_le T hT :=
    le_trans
      (Finset.sum_le_sum fun ℓ hℓ ↦
        mul_le_mul_of_nonneg_right (hle ℓ (hT ℓ hℓ)) (Real.log_natCast_nonneg ℓ))
      (h.sum_mul_log_le T hT)

/-- If `e` and `e'` are negligible with exponents `C` and `C'`, then `e + e'` is negligible with
exponent `max C C' + 1`. -/
theorem IsNegligible.add {C C' : ℕ} {e e' : ℕ → ℝ} (h : D.IsNegligible C e)
    (h' : D.IsNegligible C' e') :
    D.IsNegligible (max C C' + 1) (fun ℓ ↦ e ℓ + e' ℓ) where
  nonneg ℓ := add_nonneg (h.nonneg ℓ) (h'.nonneg ℓ)
  sum_mul_log_le T hT := by
    -- Normalise both families to the common exponent `max C C'`, then use `2 ≤ x`.
    have hM := h.mono_exponent (le_max_left C C')
    have hM' := h'.mono_exponent (le_max_right C C')
    have hx : (2 : ℝ) ≤ x := le_trans (by norm_num) D.ten_pow_twelve_pow_four_le_cutoff
    calc ∑ ℓ ∈ T, (e ℓ + e' ℓ) * Real.log ℓ
        = ∑ ℓ ∈ T, (e ℓ * Real.log ℓ + e' ℓ * Real.log ℓ) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          ring
      _ = (∑ ℓ ∈ T, e ℓ * Real.log ℓ) + ∑ ℓ ∈ T, e' ℓ * Real.log ℓ :=
          Finset.sum_add_distrib
      _ ≤ (x : ℝ) ^ max C C' + (x : ℝ) ^ max C C' :=
          add_le_add (hM.sum_mul_log_le T hT) (hM'.sum_mul_log_le T hT)
      _ = 2 * (x : ℝ) ^ max C C' := by ring
      _ ≤ (x : ℝ) * (x : ℝ) ^ max C C' := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (x : ℝ) ^ (max C C' + 1) := by rw [pow_succ]; ring

end AdmissibleData

end TauCeti.OneSidedBound
