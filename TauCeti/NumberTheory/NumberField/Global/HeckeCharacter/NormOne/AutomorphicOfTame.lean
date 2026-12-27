/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight

/-!
# Tame characters of the norm-one ideles as automorphic characters

A weight-zero tame character `ϑ` of the norm-one ideles of a CM field `E` is read as an automorphic
character of `U(1)` (`TauCeti.GlobalNumberFields.NormOneTameCharacter.automorphicCharacter`); this
commutes with `1`, products and powers. Its character has weight `0` and tame part its residue
characters (`TauCeti.GlobalNumberFields.NormOneTameCharacter.hasWeightTamePart`).

## References

`hasWeightTamePart` is the weight-zero case of `New.Data.isTameFor_of_hasWeight` in
`src/New/OneLift/ComparisonOperator/ExchangeData.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean), where twists carry their
tame parts by definition.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace GlobalNumberFields.NormOneTameCharacter

variable {T : Finset (HeightOneSpectrum (𝓞 E))}

/-- A weight-zero tame character of the norm-one ideles, read as an automorphic character of
`U(1)`. -/
def automorphicCharacter (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter ϑ.toContinuousMonoidHom ϑ.apply_principal

omit [IsCMField E] in
/-- The automorphic character of a tame character takes its values. -/
@[simp]
theorem coe_automorphicCharacter_apply (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    (ϑ.automorphicCharacter.val x : ℂ) = ϑ.toContinuousMonoidHom x :=
  coe_circleNormOneAutomorphicCharacter_apply _ _ x

omit [IsCMField E] in
/-- The automorphic character of the trivial tame character is trivial. -/
@[simp]
theorem automorphicCharacter_one :
    (1 : NormOneTameCharacter (maximalRealSubfield E) E T).automorphicCharacter = 1 := by
  ext x
  simp

omit [IsCMField E] in
/-- The automorphic character of a product is the product. -/
@[simp]
theorem automorphicCharacter_mul (ϑ ψ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    (ϑ * ψ).automorphicCharacter = ϑ.automorphicCharacter * ψ.automorphicCharacter := by
  ext x
  simp

omit [IsCMField E] in
/-- The automorphic character of a power is the power. -/
@[simp]
theorem automorphicCharacter_pow (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T)
    (n : ℕ) : (ϑ ^ n).automorphicCharacter = ϑ.automorphicCharacter ^ n := by
  ext x
  simp

/-- A tame character has weight `0` and tame part its residue characters. -/
theorem hasWeightTamePart (Φ : CMType E) (ϑ : NormOneTameCharacter (maximalRealSubfield E) E T) :
    Φ.HasWeightTamePart 0 ϑ.residueCharacter ϑ.toContinuousMonoidHom := by
  refine CMType.hasWeightTamePart_iff.2 fun x hx ↦ ?_
  rw [CMType.normOneWeightCharacter_zero, one_apply, one_mul]
  exact ϑ.apply_integral x hx

end GlobalNumberFields.NormOneTameCharacter

end TauCeti
