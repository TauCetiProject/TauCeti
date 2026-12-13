/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic

/-!
# Conjugation of real infinite adeles of a CM field

For any field `E`, `TauCeti.invSqrtTwo E` (in
`TauCeti.NumberTheory.NumberField.Global.Adeles.Basic`) is the infinite adele with component
`1/√2` at every infinite place, satisfying `2 · r · r = 1` (`TauCeti.two_mul_invSqrtTwo_mul_self`).
When `E` is an algebraic CM field, with the conjugation of the infinite adeles
(`NumberField.IsCMField.infiniteAdeleConj`) every real infinite adele is self-adjoint
(`TauCeti.star_infiniteAdeleOfReal`), in particular `1/√2` (`TauCeti.star_invSqrtTwo`), which
together with `TauCeti.two_mul_invSqrtTwo_mul_self` makes `r · (1, −1; 1, 1)` a unitary matrix over
the infinite adeles.
-/

public section
noncomputable section

open NumberField ComplexConjugate

namespace TauCeti

variable (E : Type*) [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- **Real infinite adeles of a CM field are self-adjoint**: complex conjugation fixes them. -/
@[simp]
theorem star_infiniteAdeleOfReal (a : ℝ) :
    star (infiniteAdeleOfReal E a) = infiniteAdeleOfReal E a := by
  funext w
  apply (InfinitePlace.Completion.isometry_extensionEmbedding w).injective
  rw [InfiniteAdeleRing.extensionEmbedding_star_apply, extensionEmbedding_infiniteAdeleOfReal,
    Complex.conj_ofReal]

/-- The infinite adele `1/√2` of a CM field is fixed by complex conjugation. -/
@[simp]
theorem star_invSqrtTwo : star (invSqrtTwo E) = invSqrtTwo E := by
  rw [invSqrtTwo_eq_infiniteAdeleOfReal, star_infiniteAdeleOfReal]

end TauCeti
