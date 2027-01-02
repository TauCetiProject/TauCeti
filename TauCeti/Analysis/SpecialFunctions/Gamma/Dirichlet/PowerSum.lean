/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.CoordinateSimplex
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Gamma.Dirichlet.Simplex

/-!
# Power-sum moments of the coordinate simplex

Expand the power by the multinomial theorem and integrate the monomials
by Dirichlet's formula. All weak compositions occur, so at exponent zero
the all-zero tuple contributes the constant term. In the grouping by
support size in Maynard's Lemma 8.1 the sum needs to start at zero.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Lemma 8.1, equations (8.2)–(8.6).
-/

public section

open Finset MeasureTheory

namespace TauCeti

/-- Dirichlet's simplex integral for natural powers, including the power of the unused mass. -/
theorem integral_coordinateSimplex_prod_pow {k : ℕ} (a : ℕ) (p : Fin k → ℕ) :
    ∫ t in coordinateSimplex (Fin k), (1 - ∑ i, t i) ^ a * ∏ i, t i ^ p i =
      (a.factorial : ℝ) * (∏ i, (p i).factorial : ℝ) / (k + a + ∑ i, p i).factorial := by
  let z : Fin (k + 1) → ℂ := Fin.snoc (fun i ↦ (p i : ℂ) + 1) (a + 1)
  have hz : ∀ i, 0 < (z i).re := by
    refine Fin.lastCases ?_ fun i ↦ ?_ <;>
      simp only [z, Fin.snoc_last, Fin.snoc_castSucc, Complex.add_re, Complex.natCast_re,
        Complex.one_re] <;> positivity
  have hs : ∑ i, z i = ((k + a + ∑ i, p i : ℕ) : ℂ) + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [z, Fin.snoc_castSucc, Fin.snoc_last, sum_add_distrib, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_sum]
    ring
  have h := integral_simplex_dirichlet z hz
  rw [hs, Complex.Gamma_nat_eq_factorial, Fin.prod_univ_castSucc] at h
  simp only [z, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel_right,
    Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  rw [show coordinateSimplex (Fin k) =
    {t : Fin k → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} from Set.ext (mem_coordinateSimplex _)]
  simpa only [mul_comm (a.factorial : ℂ)] using h

/-- Maynard's Lemma 8.1 for a weighted power sum. The weights can have either sign.
Weak compositions include the zero tuple when `b = 0`. -/
theorem integral_coordinateSimplex_weightedPowerSum {k : ℕ} (w : Fin k → ℝ) (a j b : ℕ) :
    ∫ t in coordinateSimplex (Fin k), (1 - ∑ i, t i) ^ a * (∑ i, w i * t i ^ j) ^ b =
      (a.factorial * b.factorial : ℝ) / (k + a + j * b).factorial *
        ∑ v ∈ Finset.Nat.antidiagonalTuple k b,
          ∏ i, w i ^ v i * (((j * v i).factorial : ℝ) / (v i).factorial) := by
  let c (v : Fin k → ℕ) := (Nat.multinomial univ v : ℝ) * ∏ i, w i ^ v i
  let f (v : Fin k → ℕ) (t : Fin k → ℝ) :=
    c v * ((1 - ∑ i, t i) ^ a * ∏ i, t i ^ (j * v i))
  have expand (t : Fin k → ℝ) :
      (1 - ∑ i, t i) ^ a * (∑ i, w i * t i ^ j) ^ b =
        ∑ v ∈ Finset.Nat.antidiagonalTuple k b, f v t := by
    rw [sum_pow_eq_sum_piAntidiag, piAntidiag_univ_fin_eq_antidiagonalTuple, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [mul_pow, prod_mul_distrib, ← pow_mul, f, c]
    ring
  have hi (v : Fin k → ℕ) : IntegrableOn (f v) (coordinateSimplex (Fin k)) := by
    have hc : Continuous (f v) := by
      unfold f
      fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_coordinateSimplex _)
  simp_rw [expand]
  rw [integral_finsetSum _ (fun v _ ↦ hi v), mul_sum]
  refine sum_congr rfl fun v hv ↦ ?_
  have hvb := Finset.Nat.mem_antidiagonalTuple.mp hv
  have hprod : (∏ i, ((v i).factorial : ℝ)) ≠ 0 := by positivity
  have hm : (Nat.multinomial univ v : ℝ) =
      b.factorial / (∏ i, ((v i).factorial : ℝ)) := by
    rw [eq_div_iff hprod, mul_comm, ← hvb]
    exact_mod_cast Nat.multinomial_spec univ v
  unfold f c
  rw [integral_const_mul, integral_coordinateSimplex_prod_pow, ← mul_sum, hvb, hm,
    prod_mul_distrib, prod_div_distrib]
  ring

/-- The moment of the unused mass, corresponding to the constant power of the power sum. -/
theorem integral_coordinateSimplex_one_sub_sum_pow (k a : ℕ) :
    ∫ t in coordinateSimplex (Fin k), (1 - ∑ i, t i) ^ a =
      (a.factorial : ℝ) / (k + a).factorial := by
  simpa using integral_coordinateSimplex_prod_pow a (fun _ : Fin k ↦ 0)

end TauCeti
