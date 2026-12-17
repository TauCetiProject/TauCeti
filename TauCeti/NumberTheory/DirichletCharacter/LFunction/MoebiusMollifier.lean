/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticFunction.TruncatedMoebius
import TauCeti.NumberTheory.LSeries.Deriv

/-!
# The finite Möbius mollifier of a Dirichlet L-function

The mollifier is the Dirichlet polynomial with coefficients `χ(n) μ(n)` at `1 ≤ n ≤ X`.
Multiplying by the Dirichlet L-function gives a series with coefficients `χ(n)` times the
truncated Möbius divisor sum. In particular, up to the cutoff only the unit coefficient survives.
This cancellation is used in Montgomery's zero detector.

## References

* E. Bombieri, *Le grand crible dans la théorie analytique des nombres*, Astérisque 18 (1987),
  §10, proof of Théorème 20, pp. 77–78.
-/

public section

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius LSeries.notation

namespace DirichletCharacter

/-- The finite Dirichlet polynomial with coefficients `χ(n) μ(n)` up to and including `X`. -/
noncomputable def moebiusMollifier {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Ioc 0 X, LSeries.term (fun k ↦ if k ≤ X then χ (k : ZMod N) * (μ k : ℂ) else 0) s n

/-- The finite-sum formula for the Möbius mollifier. -/
theorem moebiusMollifier_def {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℕ) (s : ℂ) :
    χ.moebiusMollifier X s = ∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (μ n : ℂ) / (n : ℂ) ^ s := by
  refine sum_congr rfl fun n hn ↦ ?_
  rw [LSeries.term_of_ne_zero (mem_Ioc.mp hn).1.ne', ite_eq_left (mem_Ioc.mp hn).2]

/-- The mollifier of length zero is the empty sum. -/
@[simp]
theorem moebiusMollifier_zero {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    χ.moebiusMollifier 0 s = 0 := by
  simp [moebiusMollifier_def]

/-- The mollifier of length one consists only of the unit term. -/
@[simp]
theorem moebiusMollifier_one {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    χ.moebiusMollifier 1 s = 1 := by
  rw [moebiusMollifier_def, Nat.Ioc_succ_singleton]
  simp

/-- The Möbius mollifier is entire. -/
@[fun_prop]
theorem differentiable_moebiusMollifier {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℕ) :
    Differentiable ℂ (χ.moebiusMollifier X) :=
  LSeries.differentiable_sum_term _ _

private theorem LSeriesHasSum_moebiusMollifier {N : ℕ} (χ : DirichletCharacter ℂ N)
    (X : ℕ) (s : ℂ) :
    LSeriesHasSum (fun n ↦ if n ≤ X then χ (n : ZMod N) * (μ n : ℂ) else 0) s
      (χ.moebiusMollifier X s) := by
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  · have hnx : ¬ n ≤ X := fun h ↦ hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn₀, h⟩)
    simp [LSeries.term_of_ne_zero hn₀, hnx]

private theorem convolution_moebiusMollifier {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℕ) :
    (fun n : ℕ ↦ χ (n : ZMod N)) ⍟
        (fun n ↦ if n ≤ X then χ (n : ZMod N) * (μ n : ℂ) else 0) =
      fun n : ℕ ↦ χ (n : ZMod N) * (truncatedMoebiusDivisorSum X n : ℂ) := by
  let m (n : ℕ) : ℂ := if n ≤ X then (μ n : ℂ) else 0
  let c (n : ℕ) : ℂ := χ (n : ZMod N)
  have hm : (fun n : ℕ ↦ if n ≤ X then χ (n : ZMod N) * (μ n : ℂ) else 0) = c * m := by
    ext n
    by_cases hn : n ≤ X <;> simp [m, c, hn]
  have hc : (fun n : ℕ ↦ χ (n : ZMod N)) = c * 1 := (mul_one c).symm
  calc
    _ = c * 1 ⍟ (c * m) := congrArg₂ LSeries.convolution hc hm
    _ = c * (1 ⍟ m) := mul_convolution_distrib χ 1 m
    _ = _ := by
      ext n
      simp only [Pi.mul_apply, LSeries.convolution_def, Pi.one_apply, one_mul,
        truncatedMoebiusDivisorSum_apply, Int.cast_sum, sum_filter]
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d ↦ m d)]
      simp only [c, m, Int.cast_ite, Int.cast_zero]

/-- In the half-plane of absolute convergence, the product of `L(s, χ)` and the finite Möbius
mollifier has coefficients `χ(n) ∑_{d ∣ n, d ≤ X} μ(d)`. -/
theorem LSeriesHasSum_mul_moebiusMollifier {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ (n : ZMod N) * (truncatedMoebiusDivisorSum X n : ℂ)) s
      (χ.LFunction s * χ.moebiusMollifier X s) := by
  rw [← convolution_moebiusMollifier, χ.LFunction_eq_LSeries hs]
  exact (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum.convolution
    (LSeriesHasSum_moebiusMollifier χ X s)

end DirichletCharacter
