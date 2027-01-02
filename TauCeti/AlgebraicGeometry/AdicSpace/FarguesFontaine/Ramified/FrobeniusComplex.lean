/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Ramified.Twist

/-!
# The Frobenius sequence of the twists on the Fargues–Fontaine curve

Let `q : 𝒴 ⟶ X` be the quotient by Frobenius `φ` that defines the Fargues–Fontaine curve, for
ramified Witt vectors with uniformizer `π`. The twist `𝒪(n)` is the sheaf of functions `f` on `𝒴`
with `φ f = πⁿ f`. It is the line bundle descended from `𝒪_𝒴` with the semilinear automorphism
`φₙ = π⁻ⁿ φ`. This file shows that there is a short exact sequence

```text
0 ⟶ 𝒪(n) ⟶ q_* 𝒪_𝒴 ⟶ q_* 𝒪_𝒴 ⟶ 0
```

of sheaves of `𝒪_X`-modules with second map `φₙ - 1`.

As in `TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Ramified.Twist`, that `𝒪_𝒴` is a sheaf is
a hypothesis.

## Main definitions

* `TauCeti.FarguesFontaine.ramifiedTwistShortComplex`: the complex `𝒪(n) ⟶ q_* 𝒪_𝒴 ⟶ q_* 𝒪_𝒴`.

## Main results

* `TauCeti.FarguesFontaine.ramifiedTwistShortComplex_g_val_app`: the second map sends a function `s`
  to `π⁻ⁿ φ(s) - s`.
* `TauCeti.FarguesFontaine.shortExact_ramifiedTwistShortComplex`: the sequence is short exact.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2.
-/

public section

noncomputable section

namespace TauCeti.FarguesFontaine

open AlgebraicGeometry AlgebraicGeometry.SheafedSpace _root_.CategoryTheory
  _root_.CategoryTheory.Limits IsLocalRing Opposite _root_.TopologicalSpace
open TauCeti.Huber TauCeti.RamifiedWittVector TauCeti.SheafOfModules

universe w v

variable {O : Type w} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {R : Type v} [CommRing R] [Algebra O R] [TopologicalSpace (RamifiedWittVector π R)]
  [IsTopologicalRing (RamifiedWittVector π R)] {ϖ : R}
  (P : PairOfDefinition (RamifiedWittVector π R))
  (hI : IsAdic (Ideal.span {algebraMap O (RamifiedWittVector π R) π, teichmuller ϖ}))
  (hπ : algebraMap O R π = 0)
  (hR : Function.Bijective fun a : R ↦ a ^ Nat.card (ResidueField O))
  (h : PreAdicSpace.isSheafy (ramifiedSpaYPreAdicSpace P hI)) (n : ℤ)

/-- The complex `𝒪(n) ⟶ q_* 𝒪_𝒴 ⟶ q_* 𝒪_𝒴` of sheaves of `𝒪_X`-modules, given by the inclusion of
`𝒪(n)` and the endomorphism `π⁻ⁿ φ - 1`. -/
abbrev ramifiedTwistShortComplex : ShortComplex (_root_.SheafOfModules.{v} (ringCatSheaf
    (ramifiedSpaXRingSheafedSpace P hI hπ hR h).sheaf)) :=
  eigensheafShortComplex.{v} (sheafMap (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h))
    (ramifiedPushforwardFrobenius P hI hπ hR h)
    (isFixedSubsheaf_ramifiedPushforwardFrobenius P hI hπ hR h).comp_eq isTerminalTop
    (ramifiedSpaXUniformizer P hI hπ hR h ^ n)

-- The fields of the complex are those of `eigensheafShortComplex`, by definition, and `𝒪(n)` is the
-- eigensheaf for `πⁿ`.
@[simp]
theorem ramifiedTwistShortComplex_X₁ :
    (ramifiedTwistShortComplex P hI hπ hR h n).X₁ = ramifiedTwist P hI hπ hR h n :=
  rfl

@[simp]
theorem ramifiedTwistShortComplex_X₂ :
    (ramifiedTwistShortComplex P hI hπ hR h n).X₂ =
      restrictedUnit.{v} (sheafMap (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h)) :=
  rfl

@[simp]
theorem ramifiedTwistShortComplex_X₃ :
    (ramifiedTwistShortComplex P hI hπ hR h n).X₃ =
      restrictedUnit.{v} (sheafMap (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h)) :=
  rfl

variable {P hI hπ hR h n} in
/-- The first map of the complex is the inclusion of the functions `s` with `φ s = πⁿ s`. -/
theorem ramifiedTwistShortComplex_f_val_app
    {U : (Opens (ramifiedSpaXRingSheafedSpace P hI hπ hR h))ᵒᵖ}
    (s : (ramifiedTwist P hI hπ hR h n).val.obj U) :
    (ramifiedTwistShortComplex P hI hπ hR h n).f.val.app U s = eigensheaf.coe s :=
  eigenSubmodule_ι_val_app s

variable {P hI hπ hR h n} in
/-- **The differential of the complex on sections**: a function `s` on `q⁻¹ U` is sent to
`π⁻ⁿ φ(s) - s`. -/
theorem ramifiedTwistShortComplex_g_val_app
    {U : (Opens (ramifiedSpaXRingSheafedSpace P hI hπ hR h))ᵒᵖ}
    (s : (pushforwardSheaf (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h)).obj.obj U) :
    (ramifiedTwistShortComplex P hI hπ hR h n).g.val.app U s =
      ((isUnit_ramifiedPushforwardStructureHom_algebraMap_self P hI hπ hR h U).unit ^ (-n)).val *
        (ramifiedPushforwardFrobenius P hI hπ hR h).hom.app U s - s := by
  refine (scaledEnd_sub_id_val_app _ _ _ _ _ s).trans ?_
  rw [← zpow_neg, hom_app_map_from_zpow _ _
    ((IsUnit.unit_spec _).trans (sheafMap_hom_app_ramifiedSpaXUniformizer ..).symm)]

/-- **The Frobenius sequence of `𝒪(n)`**: the sequence `0 ⟶ 𝒪(n) ⟶ q_* 𝒪_𝒴 ⟶ q_* 𝒪_𝒴 ⟶ 0` with
second map `π⁻ⁿ φ - 1` is exact. -/
theorem shortExact_ramifiedTwistShortComplex :
    (ramifiedTwistShortComplex P hI hπ hR h n).ShortExact :=
  shortExact_eigensheafShortComplex_sheafMap
    (φ := (ramifiedSpaYFrobeniusRingSheafedSpaceIso P hI hπ hR h).hom)
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) _
      (isColimitRamifiedQuotientRingSheafedSpaceCofork P hI hπ hR h))
    (fun _ _ ↦ (ConcreteCategory.bijective_of_isIso _).surjective)
    (nonwanderingSet_ramifiedSpaYFrobeniusRingSheafedSpaceIso_hom_hom_base P hI hπ hR h) _

end TauCeti.FarguesFontaine
