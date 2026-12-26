/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.DedekindDomain.HallIdentity
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Int.Basic
import TauCeti.FieldTheory.GaloisGroups.FactorDegrees

/-!
# Hall's identity for small modules

Over `ℤ` at `2`, the modules of length two are `ℤ/4`, with `2` automorphisms, and `(ℤ/2)²`, with
`|GL₂(𝔽₂)| = 6` automorphisms, so the sum of the inverse automorphism counts is
`1/2 + 1/6 = 2/3`.

Over `F[X]`, where `F` is a field with `q` elements, the residue field of a monic irreducible
polynomial of degree `d` has `q ^ d` elements, which gives Lemma 1.10.9 of R. P. Stanley,
*Enumerative Combinatorics, Volume 1*. For `F = 𝔽₂` and `X² + X + 1` the residue field has four
elements, not a prime number, and in length two the sum is `1/12 + 1/180 = 4/45`.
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

variable {F : Type*} [Field F] {f : F[X]}

/-- The residue field of an irreducible polynomial of degree `d` has `q ^ d` elements. -/
private theorem natCard_quotient_span (hf : Irreducible f) :
    Nat.card (F[X] ⧸ Ideal.span {f}) = Nat.card F ^ f.natDegree := by
  have : Module.Finite F (F[X] ⧸ Ideal.span {f}) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  rw [Module.natCard_eq_pow_finrank (K := F), finrank_quotient_span_eq_natDegree]

/-- Stanley's Lemma 1.10.9 in length `n`: over a field `F` with `q` elements, for an irreducible
polynomial `f` of degree `d`, the modules `∏ i, F[X] ⧸ (f ^ μ i)`, one for each partition `μ` of
`n`, satisfy `∑ 1 / |Aut| = q ^ (d (n choose 2)) / ∏_{i=1}^{n} (q ^ (d i) - 1)`. -/
theorem sum_inv_natCard_linearEquiv_polynomial [Finite F] (hf : Irreducible f) (n : ℕ) :
    ∑ μ : n.Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, F[X] ⧸ Ideal.span {f ^ μ.parts.toList.get i}) ≃ₗ[F[X]]
          Π i : Fin μ.parts.toList.length, F[X] ⧸ Ideal.span {f ^ μ.parts.toList.get i}) : ℚ)⁻¹ =
      (Nat.card F : ℚ) ^ (f.natDegree * n.choose 2) /
        ∏ i ∈ range n, ((Nat.card F : ℚ) ^ (f.natDegree * (i + 1)) - 1) := by
  have : Finite (F[X] ⧸ Ideal.span {f}) := Nat.finite_of_card_ne_zero <| by
    rw [natCard_quotient_span hf]
    exact pow_ne_zero _ Nat.card_pos.ne'
  rw [hf.sum_inv_natCard_linearEquiv, natCard_quotient_span hf]
  simp only [Nat.cast_pow, pow_mul]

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
  rw [sum_inv_natCard_linearEquiv_polynomial irreducible_X_sq_add_X_add_one_zmod_two, hdeg]
  norm_num [prod_range_succ]

end TauCeti.HallIdentityExamples
