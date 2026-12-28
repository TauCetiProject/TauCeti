/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.DedekindDomain.HallIdentity
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Int.Basic
import TauCeti.FieldTheory.GaloisGroups.FactorDegrees
import TauCeti.RingTheory.Polynomial.HallIdentity

/-!
# Hall's identity for small modules

Over `ℤ` at `2`, the modules of length two are `ℤ/4`, with `2` automorphisms, and `(ℤ/2)²`, with
`|GL₂(𝔽₂)| = 6` automorphisms, so the sum of the inverse automorphism counts is
`1/2 + 1/6 = 2/3`.

Over `𝔽₂[X]` at `X² + X + 1` the residue field has four elements, not a prime number, and in length
two the sum is `1/12 + 1/180 = 4/45`.
-/

public section

open Finset Polynomial

namespace TauCeti.HallIdentityExamples

/-- The abelian groups of order `4` have inverse automorphism counts with sum `2 / 3`. -/
theorem sum_inv_natCard_linearEquiv_int_two :
    ∑ μ : (2 : ℕ).Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, ℤ ⧸ Ideal.span {(2 : ℤ) ^ μ.parts.toList.get i}) ≃ₗ[ℤ]
          Π i : Fin μ.parts.toList.length, ℤ ⧸ Ideal.span {(2 : ℤ) ^ μ.parts.toList.get i}) :
            ℚ)⁻¹ = 2 / 3 := by
  have hcard : Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 2 := by
    simpa using Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv
  have : Finite (ℤ ⧸ Ideal.span {(2 : ℤ)}) := Nat.finite_of_card_ne_zero (by simp [hcard])
  rw [Int.prime_two.irreducible.sum_inv_natCard_linearEquiv, hcard]
  norm_num [prod_range_succ]

/-- Over `𝔽₂[X]` at `X² + X + 1`, whose residue field has four elements, the modules of length two
have inverse automorphism counts with sum `4 / 45`. -/
theorem sum_inv_natCard_linearEquiv_zmod_two :
    ∑ μ : (2 : ℕ).Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length,
            (ZMod 2)[X] ⧸ Ideal.span {(X ^ 2 + X + 1 : (ZMod 2)[X]) ^ μ.parts.toList.get i})
              ≃ₗ[(ZMod 2)[X]]
          Π i : Fin μ.parts.toList.length,
            (ZMod 2)[X] ⧸ Ideal.span {(X ^ 2 + X + 1 : (ZMod 2)[X]) ^ μ.parts.toList.get i}) :
              ℚ)⁻¹ = 4 / 45 := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  rw [irreducible_X_sq_add_X_add_one_zmod_two.sum_inv_natCard_linearEquiv_polynomial, hdeg]
  norm_num [prod_range_succ]

end TauCeti.HallIdentityExamples
