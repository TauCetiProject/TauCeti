/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.PointCount
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.Combinatorics.Words.Lyndon.Count
import TauCeti.LinearAlgebra.Matrix.Charpoly.GaussCongruence
import TauCeti.RingTheory.PowerSeries.EulerTransform
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Jacobian compatibility of a monic integer polynomial

Let `P` be a monic integer polynomial, `q` a natural number, `N_r = virtualCurveCount q hP r` the
virtual curve counts, and `M_r = ∑_{d ∣ r} μ(r / d) N_d` their Möbius sums. If `P` is the Weil
polynomial of a curve over a field with `q` elements, then `M_r` is `r` times the number of places
of degree `r` of the curve. So the counts must satisfy: `0 ≤ N_r`, `N_d ≤ N_r` for `d ∣ r`,
`0 ≤ M_r` and `r ∣ M_r`. These are the conditions of `TauCeti.IsJacobianCompatible`. This file does
not prove the statements about curves, and compatibility does not claim that a curve with these
counts exists.

The divisibility `r ∣ M_r` holds for every monic `P`, by the Gauss congruence for traces of powers
of integer matrices. Moreover `N_r = ∑_{d ∣ r} M_d`, so compatibility is equivalent to the
nonnegativity of the Möbius sums.

## Main results

* `TauCeti.natCast_dvd_sum_divisors_moebius_mul_weilPowerSum`,
  `TauCeti.natCast_dvd_sum_divisors_moebius_mul_virtualCurveCount`: `r` divides the Möbius sum of
  the power sums, and of the curve counts.
* `TauCeti.isJacobianCompatible_iff_moebius_nonneg`: `P` is compatible exactly when all Möbius
  sums of positive index are nonnegative.
* `TauCeti.isJacobianCompatible_monic_one`: the polynomial `1` is compatible.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer (2009), §5.1 and §5.2.
-/

public section

open Finset Polynomial
open scoped ArithmeticFunction.Moebius

namespace TauCeti

variable {P : ℤ[X]}

/-- A Möbius sum over the divisors `d` of `r`, reindexed by `d ↦ r / d`. -/
private theorem sum_moebius_div_mul (f : ℕ → ℤ) (r : ℕ) :
    ∑ d ∈ r.divisors, μ (r / d) * f d = ∑ d ∈ r.divisors, μ d * f (r / d) := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun a b ↦ μ a * f b),
    Nat.sum_divisorsAntidiagonal (fun a b ↦ μ a * f b)]

/-- For a monic integer polynomial `P` and every `r`, the Möbius sum
`∑_{d ∣ r} μ(r / d) s_d` of the power sums `s_d` of its roots is divisible by `r`. -/
theorem natCast_dvd_sum_divisors_moebius_mul_weilPowerSum (hP : P.Monic) (r : ℕ) :
    (r : ℤ) ∣ ∑ d ∈ r.divisors, μ (r / d) * weilPowerSum hP d := by
  rw [sum_moebius_div_mul]
  simp only [weilPowerSum_eq_trace_companion_pow]
  exact P.companion.natCast_dvd_sum_divisors_moebius_mul_trace_pow r

/-- For a monic integer polynomial `P` and all `q` and `r`, the Möbius sum
`∑_{d ∣ r} μ(r / d) N_d` of the virtual curve counts is divisible by `r`. -/
theorem natCast_dvd_sum_divisors_moebius_mul_virtualCurveCount (q : ℕ) (hP : P.Monic) (r : ℕ) :
    (r : ℤ) ∣ ∑ d ∈ r.divisors, μ (r / d) * virtualCurveCount q hP d := by
  have hpow (x : ℤ) : (r : ℤ) ∣ ∑ d ∈ r.divisors, μ (r / d) * x ^ d := by
    rw [sum_moebius_div_mul (x ^ ·)]
    exact Int.natCast_dvd_sum_divisors_moebius_mul_pow x r
  have hsum : ∑ d ∈ r.divisors, μ (r / d) * virtualCurveCount q hP d =
      ∑ d ∈ r.divisors, μ (r / d) * (q : ℤ) ^ d + ∑ d ∈ r.divisors, μ (r / d) * 1 ^ d -
        ∑ d ∈ r.divisors, μ (r / d) * weilPowerSum hP d := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [virtualCurveCount_def, one_pow]
    ring
  rw [hsum]
  exact dvd_sub (dvd_add (hpow q) (hpow 1))
    (natCast_dvd_sum_divisors_moebius_mul_weilPowerSum hP r)

/-- A monic integer polynomial `P` is *Jacobian compatible* at `q` if its virtual curve counts
`N_r` satisfy, for every positive `r`: `N_r` is nonnegative, `N_d ≤ N_r` for every divisor `d` of
`r`, and the Möbius sum `∑_{d ∣ r} μ(r / d) N_d` is nonnegative and divisible by `r`. These are
necessary conditions on the point counts of a curve; no curve realizing the counts is claimed to
exist. See `isJacobianCompatible_iff_moebius_nonneg` for a criterion. -/
structure IsJacobianCompatible (q : ℕ) (hP : P.Monic) : Prop where
  /-- The curve counts of positive index are nonnegative. -/
  nonneg : ∀ r, 0 < r → 0 ≤ virtualCurveCount q hP r
  /-- The curve counts are monotone for divisibility. -/
  le_of_dvd : ∀ d r, 0 < r → d ∣ r → virtualCurveCount q hP d ≤ virtualCurveCount q hP r
  /-- The Möbius sums of the curve counts are nonnegative. -/
  moebius_nonneg : ∀ r, 0 < r → 0 ≤ ∑ d ∈ r.divisors, μ (r / d) * virtualCurveCount q hP d
  /-- The Möbius sum of index `r` is divisible by `r`. -/
  natCast_dvd_moebius : ∀ r : ℕ, 0 < r →
    (r : ℤ) ∣ ∑ d ∈ r.divisors, μ (r / d) * virtualCurveCount q hP d

/-- A monic integer polynomial is Jacobian compatible at `q` exactly when the Möbius sums
`∑_{d ∣ r} μ(r / d) N_d` of its virtual curve counts are nonnegative for all positive `r`. -/
theorem isJacobianCompatible_iff_moebius_nonneg {q : ℕ} {hP : P.Monic} :
    IsJacobianCompatible q hP ↔
      ∀ r, 0 < r → 0 ≤ ∑ d ∈ r.divisors, μ (r / d) * virtualCurveCount q hP d := by
  refine ⟨fun h ↦ h.moebius_nonneg, fun h ↦ ?_⟩
  -- Möbius inversion: each count is the sum of the Möbius sums over the divisors.
  have hsum : ∀ n > 0, ∑ e ∈ n.divisors, ∑ d ∈ e.divisors, μ (e / d) * virtualCurveCount q hP d =
      virtualCurveCount q hP n :=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.2 fun n _ ↦
      Nat.sum_divisorsAntidiagonal' fun a b ↦ μ a * virtualCurveCount q hP b
  refine ⟨fun r hr ↦ ?_, fun d r hr hd ↦ ?_, h,
    fun r _ ↦ natCast_dvd_sum_divisors_moebius_mul_virtualCurveCount q hP r⟩
  · rw [← hsum r hr]
    exact sum_nonneg fun e he ↦ h e (Nat.pos_of_mem_divisors he)
  · rw [← hsum d (Nat.pos_of_dvd_of_pos hd hr), ← hsum r hr]
    exact sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hr.ne' hd)
      fun e he _ ↦ h e (Nat.pos_of_mem_divisors he)

/-- The monic polynomial `1`, with virtual curve counts `q ^ r + 1`, is Jacobian compatible at
every natural number `q`. -/
theorem isJacobianCompatible_monic_one (q : ℕ) : IsJacobianCompatible q monic_one := by
  refine isJacobianCompatible_iff_moebius_nonneg.2 fun r _ ↦ ?_
  have hpow (x : ℕ) : 0 ≤ ∑ d ∈ r.divisors, μ d * (x : ℤ) ^ (r / d) := by
    have h := List.natCast_mul_card_isLyndon_eq_sum_moebius (α := Fin x) r
    rw [Nat.card_fin] at h
    rw [← h]
    positivity
  simp only [virtualCurveCount_monic_one]
  rw [sum_moebius_div_mul fun d ↦ (q : ℤ) ^ d + 1]
  simp only [mul_add, sum_add_distrib]
  exact add_nonneg (hpow q) (by simpa using hpow 1)

/-- `(X ^ 2 - 2) ^ 2` is not Jacobian compatible at `2`: its second curve count is `-3`. -/
example (hP : ((X ^ 2 - C 2) ^ 2 : ℤ[X]).Monic) : ¬ IsJacobianCompatible 2 hP := by
  intro h
  have hroot : ∀ α ∈ (X ^ 2 - C 2 : ℤ[X]).aroots ℂ, α ^ 2 = 2 := fun α hα ↦ by
    simpa [sub_eq_zero, map_ofNat] using (mem_aroots.1 hα).2
  have hsum : ((((X ^ 2 - C 2) ^ 2 : ℤ[X]).aroots ℂ).map (· ^ 2)).sum = 8 := by
    rw [aroots_pow, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_congr rfl hroot]
    rw [Multiset.map_const', Multiset.sum_replicate, IsAlgClosed.card_aroots_eq_natDegree,
      natDegree_X_pow_sub_C]
    norm_num
  have hN : (virtualCurveCount 2 hP 2 : ℂ) = -3 := by
    rw [virtualCurveCount_eq, hsum]
    norm_num
  have hN' : virtualCurveCount 2 hP 2 = -3 := by exact_mod_cast hN
  have := h.nonneg 2 two_pos
  omega

end TauCeti
