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
  refine ⟨C, hC, fun X M hX hM ↦ ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hs := h (X ^ (1 / 6 : ℝ)) M (Real.one_le_rpow hX (by norm_num)) hM
  rw [Fintype.card_fin, ← Real.rpow_mul_natCast hX0, ← Real.rpow_mul hX0] at hs
  norm_num at hs
  exact hs

/-- The uniform bound for quartics whose discriminant is strongly divisible by the
square of at least one prime above `M`. -/
theorem exists_ncard_exists_prime_stronglyDvdAt_discPoly_le (hB : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X M : ℝ, 1 ≤ X → 1 < M →
      ({f : BinaryQuartic ℤ | (fun i ↦ (f i : ℝ)) ∈ X ^ (1 / 6 : ℝ) • B ∧
        ∃ p : ℕ, p.Prime ∧ M < p ∧ (discPoly ℤ).StronglyDvdAt p ((p : ℤ) ^ 2) f}.ncard : ℝ) ≤
        C * (X ^ (5 / 6 : ℝ) / (M * Real.log M) + X ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_ncard_exists_prime_dvd_disc_pderiv_le hB
  refine ⟨C, hC, fun X M hX hM ↦ (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_)).trans
    (h X M hX hM)⟩
  · rintro f ⟨hf, p, hp, hMp, hs⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨hf, p, hp, hMp, ?_, hs.dvd_eval_pderiv (IsRegular.of_ne_zero hp0).left _⟩
    rw [← eval_discPoly]
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs.dvd_eval
  · exact (hB.smul₀ (X ^ (1 / 6 : ℝ))).finite_setOf_intCast_mem.subset fun _ hf ↦ hf.1

end TauCeti.BinaryQuartic
