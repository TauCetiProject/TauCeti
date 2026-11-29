/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.GaussianCutoff
public import TauCeti.NumberTheory.LSeries.ResidueClassTail

/-!
# Left-arc bounds for the continued von Mangoldt tail

Near `s = 1`, the pole-cleared tail is the difference between the uncut continued numerator
and a finite Dirichlet polynomial multiplied by `s - 1`. On the left arc of the prime-window
circle, the polynomial can be bounded at a real reference point to the right of the arc.
The continued term is controlled by the logarithmic derivatives of the Dirichlet L-functions.

The Gaussian normalization and the left-arc argument follow
`New.exists_prime_modEq_one_log_mem` in `grh/src/Lib/Analytic/Primes.lean` of lsernau/grh-lean
(revision `72fead1`).
-/

public section

open Complex DirichletCharacter Finset

namespace ArithmeticFunction.vonMangoldt

variable {q : ℕ} [NeZero q]

/-- On the prime-window circle, bound the Gaussian-weighted continued tail by the residue
and logarithmic derivative bound at `1 + z`, and the absolute mass of the removed terms at
`1 + v`. For `v ≥ Re z`, the comparison condition holds when the removed indices have
logarithm at most the Gaussian-shifted cutoff. The first term retains the Gaussian decay
of the uncut numerator. -/
theorem norm_gaussian_mul_residueClassTailNumerator_le (a : (ZMod q)ˣ) (S : Finset ℕ)
    {X U v M : ℝ} {z : ℂ} (hz : ‖(X : ℂ) * z‖ = 1)
    (hS : ∀ n ∈ S, (Real.log n - (U + TauCeti.LSeries.gaussianShift X z)) * (v - z.re) ≤ 0)
    (h₀ : ‖logDeriv (LFunctionTrivChar₁ q) (1 + z)‖ ≤ M)
    (h : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖logDeriv χ.LFunction (1 + z)‖ ≤ M) :
    let G := Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2)
    ‖G * residueClassTailNumerator a S z‖ ≤
      ‖G‖ * ((q.totient : ℝ)⁻¹ + ‖z‖ * M) +
        ‖z‖ * (Real.exp ((U + TauCeti.LSeries.gaussianShift X z) * v - 2) *
          ∑ n ∈ S, ‖LSeries.term (fun m ↦ (residueClass (a : ZMod q) m : ℂ)) (1 + (v : ℂ)) n‖) := by
  intro G
  have hterm (n : ℕ) (hn : n ∈ S) := TauCeti.LSeries.norm_gaussian_mul_term_le
    (fun m ↦ (residueClass (a : ZMod q) m : ℂ)) n hz (hS n hn)
  rw [residueClassTailNumerator_eq_empty_sub, mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_residueClassTailNumerator_empty_le a h₀ h)
      (norm_nonneg G)
  · rw [mul_left_comm, norm_mul, mul_sum, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (sum_le_sum hterm)) (norm_nonneg z)

end ArithmeticFunction.vonMangoldt
