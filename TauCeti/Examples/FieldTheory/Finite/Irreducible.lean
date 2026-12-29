/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.FieldTheory.Finite.Irreducible.Count
public import TauCeti.FieldTheory.Finite.Irreducible.Lyndon
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Examples for the number of monic irreducible polynomials over a finite field

Over a field with `q` elements, the number `I_q(d)` of monic irreducible polynomials of degree `d`
equals the number of Lyndon words of length `d` on `q` letters
(`Polynomial.ncard_monicIrreduciblesOfDegree_eq_card_isLyndon`), and Gauss's formula
`d I_q(d) = ∑_{e ∣ d} μ(d / e) q ^ e` computes it
(`Polynomial.natCast_mul_ncard_monicIrreduciblesOfDegree`).

* Over `𝔽₂`, `I_2(d) = 2, 1, 2, 3` for `d = 1, 2, 3, 4`: the polynomials `X` and `X + 1`; the
  quadratic `X² + X + 1`, the only one; two cubics; three quartics. The Lyndon words of these
  lengths on `{0, 1}` are `0, 1`; `01`; `001, 011`; `0001, 0011, 0111`.
* Over `𝔽₃`, `I_3(d) = 3, 3, 8, 18` for `d = 1, 2, 3, 4`.
* Over the field `𝔽₄` with four elements, `I_4(d) = 4, 6, 20` for `d = 1, 2, 3`, and there are six
  Lyndon words of length `2` on four letters, although `𝔽₄` is not `ZMod 4`: the count depends only
  on the number of elements.
* For `d = 0` both counts vanish: the only monic polynomial of degree `0` is the unit `1`, and the
  empty word is not a Lyndon word.

The counts `I_2(1) = 2` and `I_2(2) = 1` are also checked at the end of
`TauCeti.FieldTheory.Finite.Irreducible.Harmonic`; here the quadratic is identified.
-/

public section

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TauCeti.Examples.Irreducible

section F2

/-- The only monic irreducible quadratic over `𝔽₂` is `X² + X + 1`. -/
example : monicIrreduciblesOfDegree (ZMod 2) 2 = {X ^ 2 + X + 1} := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have hmem : X ^ 2 + X + 1 ∈ monicIrreduciblesOfDegree (ZMod 2) 2 := by
    refine mem_monicIrreduciblesOfDegree_iff.mpr ⟨by monicity!,
      irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun x ↦ ?_, hdeg⟩
    rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one]
    revert x
    decide
  have hcard := card_add_mul_ncard_monicIrreduciblesOfDegree (K := ZMod 2) Nat.prime_two
  rw [Nat.card_zmod] at hcard
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp
    (show (monicIrreduciblesOfDegree (ZMod 2) 2).ncard = 1 by omega)
  rw [hp, Set.mem_singleton_iff] at hmem
  rw [hp, hmem]

/-- There are two monic irreducible cubics over `𝔽₂`. -/
example : (monicIrreduciblesOfDegree (ZMod 2) 3).ncard = 2 := by
  have h := card_add_mul_ncard_monicIrreduciblesOfDegree (K := ZMod 2) Nat.prime_three
  rw [Nat.card_zmod] at h
  omega

/-- There are three monic irreducible quartics over `𝔽₂`, by Gauss's formula
`4 I_2(4) = 2 ^ 4 - 2 ^ 2`. -/
example : (monicIrreduciblesOfDegree (ZMod 2) 4).ncard = 3 := by
  have h := natCast_mul_ncard_monicIrreduciblesOfDegree (K := ZMod 2) 4
  rw [Nat.card_zmod, show Nat.divisors 4 = {1, 2, 4} by decide] at h
  simp [moebius_apply_prime Nat.prime_two, show μ 4 = 0 by decide] at h
  omega

/-- There are three monic irreducible quartics over `𝔽₂`, as many as Lyndon words of length `4`
on two letters. -/
example : (monicIrreduciblesOfDegree (ZMod 2) 4).ncard = 3 := by
  rw [ncard_monicIrreduciblesOfDegree_eq_card_isLyndon, Nat.card_zmod, Nat.card_eq_fintype_card]
  decide

/-- The Lyndon words of length `1` on `{0, 1}` are `0` and `1`. -/
example : ({w : Fin 1 → Fin 2 | (List.ofFn w).IsLyndon} : Finset _) = {![0], ![1]} := by
  decide

/-- The only Lyndon word of length `2` on `{0, 1}` is `01`. -/
example : ({w : Fin 2 → Fin 2 | (List.ofFn w).IsLyndon} : Finset _) = {![0, 1]} := by
  decide

/-- The Lyndon words of length `3` on `{0, 1}` are `001` and `011`. -/
example :
    ({w : Fin 3 → Fin 2 | (List.ofFn w).IsLyndon} : Finset _) = {![0, 0, 1], ![0, 1, 1]} := by
  decide

/-- The Lyndon words of length `4` on `{0, 1}` are `0001`, `0011` and `0111`. -/
example : ({w : Fin 4 → Fin 2 | (List.ofFn w).IsLyndon} : Finset _) =
    {![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 1]} := by
  decide

/-- There is no monic irreducible polynomial of degree `0` over `𝔽₂`, and no Lyndon word of length
`0` on two letters. -/
example : (monicIrreduciblesOfDegree (ZMod 2) 0).ncard = 0 ∧
    Nat.card {w : Fin 0 → Fin 2 // (List.ofFn w).IsLyndon} = 0 := by
  simp

end F2

section F3

/-- There are three monic irreducible polynomials of degree `1` over `𝔽₃`. -/
example : (monicIrreduciblesOfDegree (ZMod 3) 1).ncard = 3 := by
  simp

/-- There are three monic irreducible quadratics over `𝔽₃`. -/
example : (monicIrreduciblesOfDegree (ZMod 3) 2).ncard = 3 := by
  have h := card_add_mul_ncard_monicIrreduciblesOfDegree (K := ZMod 3) Nat.prime_two
  rw [Nat.card_zmod] at h
  omega

/-- There are eight monic irreducible cubics over `𝔽₃`. -/
example : (monicIrreduciblesOfDegree (ZMod 3) 3).ncard = 8 := by
  have h := card_add_mul_ncard_monicIrreduciblesOfDegree (K := ZMod 3) Nat.prime_three
  rw [Nat.card_zmod] at h
  omega

/-- There are eighteen monic irreducible quartics over `𝔽₃`, by Gauss's formula
`4 I_3(4) = 3 ^ 4 - 3 ^ 2`. -/
example : (monicIrreduciblesOfDegree (ZMod 3) 4).ncard = 18 := by
  have h := natCast_mul_ncard_monicIrreduciblesOfDegree (K := ZMod 3) 4
  rw [Nat.card_zmod, show Nat.divisors 4 = {1, 2, 4} by decide] at h
  simp [moebius_apply_prime Nat.prime_two, show μ 4 = 0 by decide] at h
  omega

end F3

section F4

/-- There are four monic irreducible polynomials of degree `1` over `𝔽₄`. -/
example : (monicIrreduciblesOfDegree (GaloisField 2 2) 1).ncard = 4 := by
  rw [ncard_monicIrreduciblesOfDegree_one, GaloisField.card 2 2 two_ne_zero]
  norm_num

/-- There are six monic irreducible quadratics over `𝔽₄`. -/
example : (monicIrreduciblesOfDegree (GaloisField 2 2) 2).ncard = 6 := by
  have h := card_add_mul_ncard_monicIrreduciblesOfDegree (K := GaloisField 2 2) Nat.prime_two
  rw [GaloisField.card 2 2 two_ne_zero] at h
  omega

/-- There are six monic irreducible quadratics over `𝔽₄`, as many as Lyndon words of length `2` on
four letters. -/
example : (monicIrreduciblesOfDegree (GaloisField 2 2) 2).ncard = 6 := by
  rw [ncard_monicIrreduciblesOfDegree_eq_card_isLyndon, GaloisField.card 2 2 two_ne_zero,
    Nat.card_eq_fintype_card]
  decide

/-- There are twenty monic irreducible cubics over `𝔽₄`. -/
example : (monicIrreduciblesOfDegree (GaloisField 2 2) 3).ncard = 20 := by
  have h := card_add_mul_ncard_monicIrreduciblesOfDegree (K := GaloisField 2 2) Nat.prime_three
  rw [GaloisField.card 2 2 two_ne_zero] at h
  omega

end F4

end TauCeti.Examples.Irreducible
