/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.FieldTheory.Finite.NormOne

/-!
# The unitary group of a signed hermitian line

Let `K` be a field with an involution `σ`. The **norm-one units** `{c ∈ Kˣ | σ c * c = 1}`
(`TauCeti.normOneSubgroup`) act on every `σ`-sesquilinear form by scalar multiplication, through
isometries. On a line, a space of dimension one, these are all the isometries of a
left-separating form (`LinearMap.normOneSubgroupEquivIsometryGroup`); in particular the unitary
group of a signed hermitian line, of either sign, is the group of norm-one units.

For a quadratic extension of finite fields `E/F` with its nontrivial automorphism `σ`, there are
`q + 1` norm-one units, where `|F| = q` (`TauCeti.FiniteField.card_normOneSubgroup`). So every
left-separating `σ`-sesquilinear form on an `E`-line has `q + 1` isometries
(`LinearMap.card_isometryGroup_of_finrank_eq_one`). This gives `|U₁(𝔽_q)| = q + 1`
(`TauCeti.SignedHermitianSpace.card_isometryGroup_of_finrank_eq_one`), against
`|GL₁(𝔽_q)| = q - 1`.
-/

public section

open Module

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {σ : E ≃ₐ[F] E}

/-- For a quadratic extension `E/F` of finite fields, with `|F| = q` and its nontrivial
automorphism `σ`, a left-separating `σ`-sesquilinear form on a line over `E` has `q + 1`
isometries. -/
theorem LinearMap.card_isometryGroup_of_finrank_eq_one [Finite E] (hσ : σ ≠ 1) {V : Type*}
    [AddCommGroup V] [Module E V] {B : V →ₛₗ[(σ : E →+* E)] V →ₗ[E] E} (hB : B.SeparatingLeft)
    (hV : finrank E V = 1) : Nat.card B.isometryGroup = Nat.card F + 1 := by
  rw [← Nat.card_congr (B.normOneSubgroupEquivIsometryGroup hB hV).toEquiv,
    TauCeti.FiniteField.card_normOneSubgroup hσ]

namespace TauCeti.SignedHermitianSpace

/-- **`|U₁(𝔽_q)| = q + 1`.** For a quadratic extension `E/F` of finite fields, with `|F| = q` and
its nontrivial automorphism `σ`, the unitary group of a signed hermitian line over `E` has
`q + 1` elements. -/
theorem card_isometryGroup_of_finrank_eq_one [Finite E]
    (hσ : σ ≠ 1) {ε : ℤˣ} {V : Type*} [AddCommGroup V] [Module E V]
    (H : SignedHermitianSpace E V (σ : E →+* E) ε) (hV : finrank E V = 1) :
    Nat.card H.form.isometryGroup = Nat.card F + 1 :=
  LinearMap.card_isometryGroup_of_finrank_eq_one hσ H.separatingLeft hV

end TauCeti.SignedHermitianSpace
