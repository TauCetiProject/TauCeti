/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.CycleIndex.WreathProduct
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GeneratingSeries

/-!
# The cycle index of `S₂ ≀ S₂`

A check of `TauCeti.of_mulActionCycleIndex_wreathProduct` on the smallest wreath product of
nontrivial symmetric groups. The group `S₂ ≀ S₂` has order `8` and acts on the four points of
`Fin 2 × Fin 2`, permuting the two blocks `{i} × Fin 2` and the two points inside each block. Its
cycle index is `h₂[h₂]`, and

`8 h₂[h₂] = p₁⁴ + 2 p₁² p₂ + 3 p₂² + 2 p₄`.

The coefficients count the elements of the group by cycle type: the identity, two transpositions,
three products of two disjoint transpositions, and two four-cycles.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, §7.24 for
  the cycle index, and Chapter 7, Appendix 2, for plethysm.
-/

public section

namespace TauCeti.Examples

open Equiv PreLambdaStructure SymmetricFunction

/-- Newton's identity `2 h₂ = p₁² + p₂`. -/
private theorem two_mul_of_stableHsymm_two :
    2 * (DirectSum.of _ 2 (stableHsymm ℤ 2) : SymmetricFunction ℤ) =
      DirectSum.of _ 1 (stablePsum ℤ one_ne_zero) ^ 2 +
        DirectSum.of _ 2 (stablePsum ℤ two_ne_zero) := by
  have h₁ : (DirectSum.of _ 1 (stableHsymm ℤ 1) : SymmetricFunction ℤ) =
      DirectSum.of _ 1 (stablePsum ℤ one_ne_zero) := by
    simpa using mul_of_stableHsymm_eq_sum ℤ 0
  have h₂ : 2 * (DirectSum.of _ 2 (stableHsymm ℤ 2) : SymmetricFunction ℤ) =
      DirectSum.of _ 2 (stablePsum ℤ two_ne_zero) +
        DirectSum.of _ 1 (stableHsymm ℤ 1) * DirectSum.of _ 1 (stablePsum ℤ one_ne_zero) := by
    simpa [Finset.Nat.antidiagonal_succ, one_add_one_eq_two] using mul_of_stableHsymm_eq_sum ℤ 1
  rw [h₂, h₁, sq, add_comm]

/-- The cycle index of `S₂ ≀ S₂` acting on `Fin 2 × Fin 2` is `h₂[h₂]`. -/
theorem of_mulActionCycleIndex_wreathProduct_perm_fin_two :
    (DirectSum.of _ _ (mulActionCycleIndex ℤ (WreathProduct (Perm (Fin 2)) (Fin 2))
        (Fin 2 × Fin 2)) : SymmetricFunction ℤ) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (DirectSum.of _ 2 (stableHsymm ℤ 2))
        (DirectSum.of _ 2 (stableHsymm ℤ 2)) := by
  rw [of_mulActionCycleIndex_wreathProduct, mulActionCycleIndex_perm, Fintype.card_fin]

/-- **The cycle index of `S₂ ≀ S₂`** acting on `Fin 2 × Fin 2` is
`(p₁⁴ + 2 p₁² p₂ + 3 p₂² + 2 p₄) / 8`. -/
theorem eight_mul_of_mulActionCycleIndex_wreathProduct_perm_fin_two :
    8 * (DirectSum.of _ _ (mulActionCycleIndex ℤ (WreathProduct (Perm (Fin 2)) (Fin 2))
        (Fin 2 × Fin 2)) : SymmetricFunction ℤ) =
      DirectSum.of _ 1 (stablePsum ℤ one_ne_zero) ^ 4 +
        2 * DirectSum.of _ 1 (stablePsum ℤ one_ne_zero) ^ 2 *
          DirectSum.of _ 2 (stablePsum ℤ two_ne_zero) +
        3 * DirectSum.of _ 2 (stablePsum ℤ two_ne_zero) ^ 2 +
        2 * DirectSum.of _ 4 (stablePsum ℤ four_ne_zero) := by
  -- Newton's identity `2 h₂ = p₁² + p₂`, and its images under `f ↦ f[h₂]` and `ψ₂`
  have h := two_mul_of_stableHsymm_two
  have hP := congrArg (plethysm ℤ (symmetricFunction (binomial ℤ))
    (DirectSum.of _ 2 (stableHsymm ℤ 2))) h
  have hA := congrArg (SymmetricFunction.adams ℤ 2) h
  simp only [map_mul, map_add, map_pow, map_ofNat, plethysm_of_stablePsum,
    symmetricFunction_binomial_adams_apply, adams_of_stablePsum, adams_one,
    AlgHom.id_apply, Nat.reduceMul] at hP hA
  rw [of_mulActionCycleIndex_wreathProduct_perm_fin_two]
  linear_combination 4 * hP + 2 * hA +
    (2 * DirectSum.of _ 2 (stableHsymm ℤ 2) + DirectSum.of _ 1 (stablePsum ℤ one_ne_zero) ^ 2 +
      DirectSum.of _ 2 (stablePsum ℤ two_ne_zero)) * h

end TauCeti.Examples
