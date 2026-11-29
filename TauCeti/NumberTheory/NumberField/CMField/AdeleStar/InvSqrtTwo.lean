/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

/-!
# Conjugation of the infinite adele `1/√2` of a CM field

For a totally complex field `E`, `TauCeti.invSqrtTwo E` (in
`TauCeti.NumberTheory.NumberField.Global.Adeles.Basic`) is the infinite adele with component
`1/√2` at every infinite place, satisfying `2 · r · r = 1` (`TauCeti.two_mul_invSqrtTwo_mul_self`).
When `E` is an algebraic CM field, with the conjugation of the infinite adeles
(`NumberField.IsCMField.infiniteAdeleConj`) it is self-adjoint (`TauCeti.star_invSqrtTwo`), and
therefore satisfies `2 · conj r · r = 1` (`TauCeti.two_mul_star_invSqrtTwo_mul_self`), which makes
`r · (1, −1; 1, 1)` a unitary matrix over the infinite adeles.
-/

public section
noncomputable section

open NumberField ComplexConjugate

namespace TauCeti

variable (E : Type*) [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- The infinite adele `1/√2` of a CM field is fixed by complex conjugation. -/
@[simp]
theorem star_invSqrtTwo : star (invSqrtTwo E) = invSqrtTwo E := by
  funext w
  apply (InfinitePlace.Completion.isometry_extensionEmbedding w).injective
  rw [InfiniteAdeleRing.extensionEmbedding_star_apply, extensionEmbedding_invSqrtTwo,
    Complex.conj_ofReal]

/-- **`2 · conj r · r = 1`** for the infinite adele `r = 1/√2` of a CM field. -/
theorem two_mul_star_invSqrtTwo_mul_self : 2 * (star (invSqrtTwo E) * invSqrtTwo E) = 1 := by
  rw [star_invSqrtTwo, two_mul_invSqrtTwo_mul_self]

end TauCeti
