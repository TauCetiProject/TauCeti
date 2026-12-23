/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction
import TauCeti.Algebra.Group.Hom.SplittingTwist

/-!
# Rank twists of base changes from `U(1)`

Let `E` be a CM field and `υ` a Hecke character of `E` inverted by complex conjugation, such as a
splitting character (`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.apply_conj`). For an
automorphic character `ν` of the norm-one torus `U(1)` and `k : ℕ`, the *rank-`k` twist* of `ν` is
the Hecke character `ν_k = ν(· / conj ·) · υ⁻ᵏ`, written `ofNormOneHom ν * υ⁻¹ ^ k`. By
`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.isSplittingOfRank_iff`, these are exactly
the characters splitting of rank `k`.

Write `υ_1` for the restriction of `υ` to the norm-one ideles, an automorphic character of `U(1)`
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicRestriction`), whose base change is
`υ²` (`TauCeti.GlobalNumberFields.HeckeCharacter.ofNormOneHom_normOneAutomorphicRestriction`).
The rank twists satisfy the identities

* `(νν′)_{k+l} = ν_k ν′_l`;
* `(ν⁻¹ υ_1^k)_k = (ν_k)⁻¹`;
* `(ν υ_1^l)_{k+2l} = ν_k`;
* `(υ_1^m)_{n+m} = υ^{m−n}`, the case of `n` signs `+1` and `m` signs `−1`;
* `(ν υ_1^{⌊n/2⌋})_n` is the base change of `ν` for `n` even and the base change times `υ⁻¹` for
  `n` odd;
* for `k + l` even, `ν_k ν′_l` is the inverse of the base change of `μ` exactly when
  `νν′ = μ⁻¹ υ_1^{(k+l)/2}`.

They are instances of the group identities of `TauCeti.Algebra.Group.Hom.SplittingTwist`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean`:
`New.AutChar.spaceChar_mul`, `New.AutChar.spaceChar_inv_mul_upsilonU1_pow`,
`New.AutChar.spaceChar_add_two_mul`, `New.AutChar.spaceChar_stdChar`,
`New.AutChar.spaceChar_rankTwist_eq_ite` and `New.AutChar.inv_spaceChar_rankTwist_inv`.
The criterion for `ν_k ν′_l` to be the inverse of a base change is adapted from
`New.Exchange.spaceChar_mul_spaceChar_eq_iff` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

## References

* M. Harris, S. S. Kudla and W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996), §1.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- Rank twists are multiplicative: `(νν′)_{k+l} = ν_k ν′_l`. -/
theorem ofNormOneHom_mul_mul_inv_pow_add (υ : HeckeCharacter E)
    (ν ν' : normOneAutomorphicCharacters E) (k l : ℕ) :
    ofNormOneHom (ν * ν') * υ⁻¹ ^ (k + l) =
      (ofNormOneHom ν * υ⁻¹ ^ k) * (ofNormOneHom ν' * υ⁻¹ ^ l) :=
  MonoidHom.map_mul_mul_inv_pow_add _ υ ν ν' k l

section Conj

variable {υ : HeckeCharacter E} (hυ : ∀ c, υ (complexConj E • c) = (υ c)⁻¹)
include hυ

/-- Inverse of a rank twist: `(ν⁻¹ υ_1^k)_k = (ν_k)⁻¹`. -/
theorem ofNormOneHom_inv_mul_normOneAutomorphicRestriction_pow_mul_inv_pow_eq_inv
    (ν : normOneAutomorphicCharacters E) (k : ℕ) :
    ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction υ ^ k) * υ⁻¹ ^ k =
      (ofNormOneHom ν * υ⁻¹ ^ k)⁻¹ :=
  MonoidHom.map_inv_mul_pow_mul_inv_pow_eq_inv _
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν k

/-- Shifting the rank by `2 l` against `υ_1^l`: `(ν υ_1^l)_{k+2l} = ν_k`. -/
theorem ofNormOneHom_mul_normOneAutomorphicRestriction_pow_mul_inv_pow_add_two_mul
    (ν : normOneAutomorphicCharacters E) (k l : ℕ) :
    ofNormOneHom (ν * normOneAutomorphicRestriction υ ^ l) * υ⁻¹ ^ (k + 2 * l) =
      ofNormOneHom ν * υ⁻¹ ^ k :=
  MonoidHom.map_mul_pow_mul_inv_pow_add_two_mul _
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν k l

/-- The standard character of `n` signs `+1` and `m` signs `−1`:
`(υ_1^m)_{n+m} = υ^{m−n}`. -/
theorem ofNormOneHom_normOneAutomorphicRestriction_pow_mul_inv_pow_add (n m : ℕ) :
    ofNormOneHom (normOneAutomorphicRestriction υ ^ m) * υ⁻¹ ^ (n + m) =
      υ ^ ((m : ℤ) - n) :=
  MonoidHom.map_pow_mul_inv_pow_add _ (ofNormOneHom_normOneAutomorphicRestriction hυ) n m

/-- Reduction of a rank twist to its parity: `(ν υ_1^{⌊n/2⌋})_n` is the base change of `ν` for `n`
even and the base change times `υ⁻¹` for `n` odd. -/
theorem ofNormOneHom_mul_normOneAutomorphicRestriction_pow_div_two_mul_inv_pow_eq_ite
    (ν : normOneAutomorphicCharacters E) (n : ℕ) :
    ofNormOneHom (ν * normOneAutomorphicRestriction υ ^ (n / 2)) * υ⁻¹ ^ n =
      if Even n then ofNormOneHom ν else ofNormOneHom ν * υ⁻¹ :=
  MonoidHom.map_mul_pow_div_two_mul_inv_pow_eq_ite _
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν n

/-- For `k` even, the rank twist `(ν⁻¹ υ_1^{k/2})_k` is the inverse of the base change of `ν`. -/
theorem ofNormOneHom_inv_mul_normOneAutomorphicRestriction_pow_div_two_mul_inv_pow_eq_inv
    (ν : normOneAutomorphicCharacters E) {k : ℕ} (hk : Even k) :
    ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction υ ^ (k / 2)) * υ⁻¹ ^ k =
      (ofNormOneHom ν)⁻¹ := by
  rw [ofNormOneHom_mul_normOneAutomorphicRestriction_pow_div_two_mul_inv_pow_eq_ite hυ,
    ite_eq_left hk, map_inv]

/-- The inverse of the parity reduction of `ν⁻¹`: `((ν⁻¹ υ_1^{⌊n/2⌋})_n)⁻¹` is the base change of
`ν` for `n` even and the base change times `υ` for `n` odd. -/
theorem inv_ofNormOneHom_inv_mul_normOneAutomorphicRestriction_pow_div_two_mul_inv_pow_eq_ite
    (ν : normOneAutomorphicCharacters E) (n : ℕ) :
    (ofNormOneHom (ν⁻¹ * normOneAutomorphicRestriction υ ^ (n / 2)) * υ⁻¹ ^ n)⁻¹ =
      if Even n then ofNormOneHom ν else ofNormOneHom ν * υ :=
  MonoidHom.inv_map_inv_mul_pow_div_two_mul_inv_pow_eq_ite _
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν n

/-- **Complementary rank twists.** If `k + l` is even, then `ν_k ν′_l` is the inverse of the base
change of an automorphic character `μ` of `U(1)` exactly when `ν ν′ = μ⁻¹ υ_1^{(k+l)/2}`. -/
theorem ofNormOneHom_mul_inv_pow_mul_ofNormOneHom_mul_inv_pow_eq_inv_iff
    (ν ν' μ : normOneAutomorphicCharacters E) {k l : ℕ} (hkl : Even (k + l)) :
    (ofNormOneHom ν * υ⁻¹ ^ k) * (ofNormOneHom ν' * υ⁻¹ ^ l) = (ofNormOneHom μ)⁻¹ ↔
      ν * ν' = μ⁻¹ * normOneAutomorphicRestriction υ ^ ((k + l) / 2) :=
  MonoidHom.map_mul_inv_pow_mul_map_mul_inv_pow_eq_inv_iff _ ofNormOneHom_injective
    (ofNormOneHom_normOneAutomorphicRestriction hυ) ν ν' μ hkl

end Conj

end TauCeti.GlobalNumberFields.HeckeCharacter
