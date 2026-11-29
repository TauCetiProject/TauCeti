/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Laplace

/-!
# Character expansion of the signed prime remainder

Character orthogonality writes the signed prime remainder in terms of first Riesz sums of
Dirichlet characters and their Legendre twists. The identity keeps the logarithmic correction
and the constants at `1` explicit; in particular it does not require the twists to be
nonprincipal. For a zero-exclusion argument, this separates the contribution of the untwisted
L-functions from the contribution with the opposite sign before taking a transform.

The normalization follows `New.lambdaKResidueClass`, `New.logDerivMean` and
`New.integral_primeRemainder` in `grh/src/New/Reduction/Zeros/PrimeError.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open ArithmeticFunction Complex Finset

namespace TauCeti.OneSidedBound

/-- The signed progression weight times the totient is the sum of the differences between
the untwisted and Legendre-twisted von Mangoldt coefficients. -/
theorem totient_mul_primeWeight_eq_sum (d q : ℕ) [Fact d.Prime] [NeZero q] (n : ℕ) :
    (q.totient : ℂ) * (primeWeight d q n : ℂ) =
      ∑ ψ : DirichletCharacter ℂ q, (ψ n - quadraticTwist d ψ n) * (Λ n : ℂ) := by
  simp only [quadraticTwist_apply_natCast, ← mul_one_sub, mul_assoc, ← sum_mul,
    DirichletCharacter.sum_characters_eq]
  by_cases hn : (n : ZMod q) = 1 <;> simp [primeWeight_def, hn, NeZero.ne q]
  ring

/-- The signed prime remainder multiplied by the cutoff and the totient is the real part of
an untwisted-minus-twisted Riesz sum with its logarithmic and linear corrections. The linear
correction uses the pole-removed `L`-functions at `1`, including for principal twists. -/
theorem mul_primeRemainder_eq_re_signed_rieszSum (d q : ℕ) [Fact d.Prime] [NeZero q]
    (y : ℝ) :
    (q.totient : ℝ) * (y * primeRemainder d q y) =
      ((∑ ψ : DirichletCharacter ℂ q,
        (rieszSum (fun n ↦ ψ n * (Λ n : ℂ)) y -
          rieszSum (fun n ↦ quadraticTwist d ψ n * (Λ n : ℂ)) y +
          (y : ℂ) * (logDeriv ψ.entireLFunction 1 -
            logDeriv (quadraticTwist d ψ).entireLFunction 1))) -
        (y : ℂ) * ((Real.log y : ℂ) - 1)).re := by
  classical
  have hprime : (q.totient : ℂ) * rieszSum (fun n ↦ (primeWeight d q n : ℂ)) y =
      ∑ ψ : DirichletCharacter ℂ q,
        (rieszSum (fun n ↦ ψ n * (Λ n : ℂ)) y -
          rieszSum (fun n ↦ quadraticTwist d ψ n * (Λ n : ℂ)) y) := by
    have hcoeff : (q.totient : ℂ) • (fun n ↦ (primeWeight d q n : ℂ)) =
        ∑ ψ : DirichletCharacter ℂ q, ((fun n : ℕ ↦ ψ n * (Λ n : ℂ)) -
          (fun n : ℕ ↦ quadraticTwist d ψ n * (Λ n : ℂ))) := by
      funext n
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply, ← sub_mul] using
        totient_mul_primeWeight_eq_sum d q n
    rw [← rieszSum_smul, hcoeff, rieszSum_sum]
    simp_rw [rieszSum_sub]
  calc
    _ = ((q.totient : ℂ) * ((y : ℂ) * (primeRemainder d q y : ℂ))).re := by
      exact_mod_cast (ofReal_re ((q.totient : ℝ) * (y * primeRemainder d q y))).symm
    _ = _ := by
      congr 1
      rw [sum_add_distrib, ← mul_sum, ofReal_primeRemainder_eq, logDerivMean_def, ← hprime]
      rcases eq_or_ne y 0 with rfl | hy
      · simp [rieszSum_eq_zero_of_le_one]
      have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.totient_pos.mpr (NeZero.pos q)).ne'
      simp only [sum_sub_distrib]
      field_simp [ofReal_ne_zero.mpr hy]
      ring

end TauCeti.OneSidedBound
