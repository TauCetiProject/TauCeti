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
Thus `TauCeti.IdeleGroup.degreeClass` is defined on the idele class group
`TauCeti.IdeleClassGroup`, the quotient `C_F = J_F / Fˣ` by principal ideles alone. The descent
equation is `TauCeti.IdeleGroup.degreeClass_comp_mk'`, and `TauCeti.IdeleGroup.degreeClass_mk`
evaluates the descended map on a representative.

See Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
[VIII §1](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf).
-/

public section
noncomputable section

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The idele class group** `C_F = J_F / Fˣ` of a function field: ideles modulo principal
ideles. -/
abbrev IdeleClassGroup (hF : IsFunctionField k F) : Type _ :=
  IdeleGroup k F ⧸ (IdeleGroup.unitEmbedding hF).range

/-- The idele class group is commutative, so all of its subgroups are normal. -/
instance (hF : IsFunctionField k F) : IsMulCommutative (IdeleClassGroup hF) :=
  ⟨⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦ QuotientGroup.induction_on b fun y ↦
    (QuotientGroup.mk_mul _ x y).symm.trans
      ((congrArg _ (mul_comm x y)).trans (QuotientGroup.mk_mul _ y x))⟩⟩

namespace IdeleGroup

/-- The degree on idele classes, obtained by descending `degree` modulo principal ideles. -/
def degreeClass (hF : IsFunctionField k F) : IdeleClassGroup hF →* Multiplicative ℤ :=
  QuotientGroup.lift (unitEmbedding hF).range degree <|
    (MonoidHom.range_le_ker_iff (unitEmbedding hF) degree).2
      (MonoidHom.ext fun z => by simp [MonoidHom.comp_apply])

/-- Precomposing `degreeClass` with the quotient homomorphism recovers the idele degree. -/
@[simp]
theorem degreeClass_comp_mk' (hF : IsFunctionField k F) :
    (degreeClass hF).comp (QuotientGroup.mk' (unitEmbedding hF).range) = degree := by
  rw [degreeClass, QuotientGroup.lift_comp_mk']

/-- Evaluating `degreeClass` on a representative gives its idele degree. -/
@[simp]
theorem degreeClass_mk (hF : IsFunctionField k F) (x : IdeleGroup k F) :
    degreeClass hF (x : IdeleClassGroup hF) = degree x := by
  rw [degreeClass, QuotientGroup.lift_mk]

end IdeleGroup

end TauCeti
