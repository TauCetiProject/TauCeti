/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Idele.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Degree of function-field ideles

`TauCeti.IdeleGroup.degree` composes the idele divisor homomorphism
`TauCeti.IdeleGroup.divisorHom` with the divisor degree `TauCeti.Divisor.degree`.
The product formula `TauCeti.Divisor.degree_principal` makes it trivial on principal ideles.
Thus `TauCeti.IdeleGroup.degreeClass` is defined on idele classes, the quotient by principal
ideles alone.

This is the first API bullet of `ArithmeticGaloisDuality/README.md` §R02.3.2.
See Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, VIII §1.
-/

public section
noncomputable section

namespace TauCeti.IdeleGroup

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The idele degree is the degree of its divisor, with target `Multiplicative ℤ`. -/
def degree : IdeleGroup k F →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicativeRight (Divisor.degree.comp divisorHom)

/-- Evaluating the idele degree gives the `Divisor.degree` of the associated divisor. -/
@[simp]
theorem degree_apply (x : IdeleGroup k F) :
    degree x = Multiplicative.ofAdd (Divisor.degree (divisor x)) := by
  rw [degree]
  simp only [AddMonoidHom.coe_toMultiplicativeRight, Function.comp_apply,
    AddMonoidHom.comp_apply, divisorHom_ofMul]

/-- The product formula makes the degree of an idele in the image of `unitEmbedding` trivial. -/
theorem degree_unitEmbedding (hF : IsFunctionField k F) (z : Fˣ) :
    degree (unitEmbedding hF z) = 1 := by
  rw [degree_apply, divisor_unitEmbedding, Divisor.degree_principal, ofAdd_zero]

/-- The degree on idele classes, obtained by descending `degree` modulo principal ideles. -/
def degreeClass (hF : IsFunctionField k F) :
    (IdeleGroup k F ⧸ (unitEmbedding hF).range) →* Multiplicative ℤ :=
  QuotientGroup.lift (unitEmbedding hF).range degree (by
    rintro _ ⟨z, rfl⟩
    exact MonoidHom.mem_ker.mpr (degree_unitEmbedding hF z))

/-- Evaluating `degreeClass` on a representative gives its idele degree. -/
@[simp]
theorem degreeClass_mk (hF : IsFunctionField k F) (x : IdeleGroup k F) :
    degreeClass hF (x : IdeleGroup k F ⧸ (unitEmbedding hF).range) = degree x := by
  rw [degreeClass, QuotientGroup.lift_mk]

end TauCeti.IdeleGroup
