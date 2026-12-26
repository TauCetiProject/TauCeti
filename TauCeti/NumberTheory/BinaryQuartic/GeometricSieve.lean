/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.DiscriminantLocus
public import TauCeti.RingTheory.MvPolynomial.StronglyDvd
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.GeometricSieve.Ekedahl

/-!
# The geometric sieve for binary quartic discriminants

In a bounded region dilated by `X ^ (1/6)`, the integral binary quartics whose discriminant
is strongly divisible by `p²` at some prime `p > M` number
`O(X ^ (5/6) / (M * log M) + X ^ (2/3))`. The same bound holds on the larger set where
the discriminant and its derivative in the final coefficient vanish modulo a common prime
above `M`. This distinction matters because vanishing of just one partial derivative modulo
`p` does not imply strong divisibility.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §2.6,
  Theorem 2.18.
-/

public section

open MvPolynomial
open scoped Pointwise

namespace TauCeti.BinaryQuartic

variable {B : Set (BinaryQuartic ℝ)}

/-- Substitute the quartic dilation `r = X ^ (1/6)` in the five-variable sieve bound. -/
private theorem sieve_bound_sixth_root {N : ℝ → ℝ → ℕ} {C : ℝ}
    (h : ∀ r M : ℝ, 1 ≤ r → 1 < M → (N r M : ℝ) ≤
      C * (r ^ Fintype.card (Fin 5) / (M * Real.log M) +
        r ^ ((Fintype.card (Fin 5) : ℝ) - 1))) :
    ∀ X M : ℝ, 1 ≤ X → 1 < M → (N (X ^ (1 / 6 : ℝ)) M : ℝ) ≤
      C * (X ^ (5 / 6 : ℝ) / (M * Real.log M) + X ^ (2 / 3 : ℝ)) := by
  intro X M hX hM
  have hX0 : 0 ≤ X := by linarith
  have hs := h (X ^ (1 / 6 : ℝ)) M (Real.one_le_rpow hX (by norm_num)) hM
  rw [Fintype.card_fin, ← Real.rpow_mul_natCast hX0, ← Real.rpow_mul hX0] at hs
  norm_num at hs
  exact hs

/-- The uniform bound for quartics reducing into the locus `V(Δ, ∂Δ/∂e)` at some prime
above `M`. -/
theorem exists_ncard_exists_prime_dvd_disc_pderiv_le (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X M : ℝ, 1 ≤ X → 1 < M →
      ({f : BinaryQuartic ℤ | (fun i ↦ (f i : ℝ)) ∈ X ^ (1 / 6 : ℝ) • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ (p : ℤ) ∣ disc f ∧
          (p : ℤ) ∣ eval f (pderiv (Fin.last 4) (discPoly ℤ))}.ncard : ℝ) ≤
        C * (X ^ (5 / 6 : ℝ) / (M * Real.log M) + X ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := GeometricSieve.exists_ncard_exists_prime_dvd_eval_le_of_isRelPrime
    (f := discPoly ℤ) (g := pderiv (Fin.last 4) (discPoly ℤ)) (by
      rw [← pderiv_map, map_discPoly]
      exact isRelPrime_discPoly_pderiv (by norm_num) (by norm_num)) hB
  refine ⟨C, hC, ?_⟩
  simpa only [eval_discPoly] using sieve_bound_sixth_root h

/-- The uniform bound for quartics whose discriminant is strongly divisible by the
square of at least one prime above `M`. -/
theorem exists_ncard_exists_prime_stronglyDvdAt_discPoly_le (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X M : ℝ, 1 ≤ X → 1 < M →
      ({f : BinaryQuartic ℤ | (fun i ↦ (f i : ℝ)) ∈ X ^ (1 / 6 : ℝ) • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ (discPoly ℤ).StronglyDvdAt p ((p : ℤ) ^ 2) f}.ncard : ℝ) ≤
        C * (X ^ (5 / 6 : ℝ) / (M * Real.log M) + X ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := GeometricSieve.exists_ncard_exists_prime_stronglyDvdAt_le_of_isRelPrime
    (discPoly ℤ) (Fin.last 4) (by
      rw [map_discPoly]
      exact isRelPrime_discPoly_pderiv (by norm_num) (by norm_num)) hB
  exact ⟨C, hC, sieve_bound_sixth_root h⟩

end TauCeti.BinaryQuartic
