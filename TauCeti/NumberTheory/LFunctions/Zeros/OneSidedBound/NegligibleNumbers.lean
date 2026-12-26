/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Negligible numbers against the initial cutoff

Fix a natural number `x`, the initial cutoff of a one-sided bound. A family of reals `e : ℕ → ℝ`,
nonnegative at every prime, is **negligible with exponent `C`**
(`TauCeti.OneSidedBound.IsNegligible`) if `∑_{ℓ ∈ T} e ℓ · log ℓ ≤ x ^ C` for every finite set `T`
of primes. Only the values of `e` at primes enter this bound.

These numbers measure the per-prime losses that must be dominated by the admissible scales. When
the denominators of a regular family of twists are distributed over the primes, the local error
terms at each prime are negligible, so their log-weighted sum over any finite set of primes is
bounded by a fixed power of `x`. Comparing that sum, together with the main local loss, against the
denominator budget is a separate step that uses the scale inequalities of the data; the finite-set
quantifier is what lets several such losses be combined without a convergence hypothesis.

## Main definitions

* `TauCeti.OneSidedBound.IsNegligible`: negligible families with a given exponent.

## Main results

* `TauCeti.OneSidedBound.isNegligible_single`: a family supported at a single natural number `ℓ₀` is
  negligible once its one weighted term fits under `x ^ C`.
* `TauCeti.OneSidedBound.IsNegligible.mono_exponent`: a negligible family stays negligible when the
  exponent is increased, provided `0 < x`.
* `TauCeti.OneSidedBound.IsNegligible.mono`: a family nonnegative at the primes and pointwise below
  (at the primes) a negligible one is negligible with the same exponent.
* `TauCeti.OneSidedBound.IsNegligible.add`: if `e` and `e'` are negligible with exponents `C` and
  `C'`, and `2 ≤ x`, then `e + e'` is negligible with exponent `max C C' + 1`.

## Attribution

Adapted from `New.Data.IsNegligible` in `src/New/Determinant/Twist/FitTwists.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the bound
is `D.x ^ C` for the data's cutoff `D.x`; here it is `x ^ C` for the cutoff parameter `x`, with the
closure lemmas taking the cutoff inequalities `0 < x`/`2 ≤ x` directly, as hypotheses that
admissible data discharge via `AdmissibleData.x_pos`/`AdmissibleData.three_pow_eight_le_cutoff`.
-/

public section

namespace TauCeti.OneSidedBound

/-- A family of reals `e : ℕ → ℝ`, nonnegative at every prime, is **negligible with exponent `C`**
against the initial cutoff `x` if, over every finite set `T` of primes,
`∑_{ℓ ∈ T} e ℓ · log ℓ ≤ x ^ C`. Only the values of `e` at primes enter the sum bound. -/
structure IsNegligible (x C : ℕ) (e : ℕ → ℝ) : Prop where
  /-- The numbers `e ℓ` are nonnegative at every prime `ℓ`. -/
  nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) : 0 ≤ e ℓ
  /-- The sum of `e ℓ · log ℓ` over a finite set of primes is at most `x ^ C`. -/
  sum_mul_log_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∑ ℓ ∈ T, e ℓ * Real.log ℓ ≤ (x : ℝ) ^ C

variable {x : ℕ}

/-- A family supported at a single natural number `ℓ₀`, with value `a ≥ 0` there, is negligible with
exponent `C` as soon as its only weighted term `a · log ℓ₀` fits under `x ^ C`. When `ℓ₀` is prime
and `a > 0` this is a nondegenerate negligible family. -/
theorem isNegligible_single {C ℓ₀ : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hle : a * Real.log ℓ₀ ≤ (x : ℝ) ^ C) :
    IsNegligible x C (fun ℓ ↦ if ℓ = ℓ₀ then a else 0) where
  nonneg ℓ _ := by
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
theorem IsNegligible.mono_exponent {C C' : ℕ} {e : ℕ → ℝ} (h : IsNegligible x C e) (hx : 0 < x)
    (hC : C ≤ C') : IsNegligible x C' e where
  nonneg := h.nonneg
  sum_mul_log_le T hT :=
    (h.sum_mul_log_le T hT).trans
      (pow_le_pow_right₀ (by exact_mod_cast hx) hC)

/-- A family nonnegative at the primes and pointwise below a negligible one at the primes is itself
negligible, with the same exponent. -/
theorem IsNegligible.mono {C : ℕ} {e e' : ℕ → ℝ} (h : IsNegligible x C e')
    (hnonneg : ∀ ℓ, ℓ.Prime → 0 ≤ e ℓ) (hle : ∀ ℓ, ℓ.Prime → e ℓ ≤ e' ℓ) :
    IsNegligible x C e where
  nonneg := hnonneg
  sum_mul_log_le T hT :=
    le_trans
      (Finset.sum_le_sum fun ℓ hℓ ↦
        mul_le_mul_of_nonneg_right (hle ℓ (hT ℓ hℓ)) (Real.log_natCast_nonneg ℓ))
      (h.sum_mul_log_le T hT)

/-- If `e` and `e'` are negligible with exponents `C` and `C'`, and `2 ≤ x`, then `e + e'` is
negligible with exponent `max C C' + 1`. -/
theorem IsNegligible.add {C C' : ℕ} {e e' : ℕ → ℝ} (h : IsNegligible x C e)
    (h' : IsNegligible x C' e') (hx : 2 ≤ x) :
    IsNegligible x (max C C' + 1) (fun ℓ ↦ e ℓ + e' ℓ) where
  nonneg ℓ hℓ := add_nonneg (h.nonneg ℓ hℓ) (h'.nonneg ℓ hℓ)
  sum_mul_log_le T hT := by
    -- Normalise both families to the common exponent `max C C'`, then use `2 ≤ x`.
    have hx₀ : 0 < x := by omega
    have hM := h.mono_exponent hx₀ (le_max_left C C')
    have hM' := h'.mono_exponent hx₀ (le_max_right C C')
    have hxr : (2 : ℝ) ≤ x := by exact_mod_cast hx
    calc ∑ ℓ ∈ T, (e ℓ + e' ℓ) * Real.log ℓ
        = ∑ ℓ ∈ T, (e ℓ * Real.log ℓ + e' ℓ * Real.log ℓ) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          ring
      _ = (∑ ℓ ∈ T, e ℓ * Real.log ℓ) + ∑ ℓ ∈ T, e' ℓ * Real.log ℓ :=
          Finset.sum_add_distrib
      _ ≤ (x : ℝ) ^ max C C' + (x : ℝ) ^ max C C' :=
          add_le_add (hM.sum_mul_log_le T hT) (hM'.sum_mul_log_le T hT)
      _ = 2 * (x : ℝ) ^ max C C' := by ring
      _ ≤ (x : ℝ) * (x : ℝ) ^ max C C' := mul_le_mul_of_nonneg_right hxr (by positivity)
      _ = (x : ℝ) ^ (max C C' + 1) := by rw [pow_succ]; ring

end TauCeti.OneSidedBound
