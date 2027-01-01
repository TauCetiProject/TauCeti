/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.ShortExact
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

/-- **The Frobenius sequence of `𝒪(n)`**: the sequence `0 ⟶ 𝒪(n) ⟶ q_* 𝒪_𝒴 ⟶ q_* 𝒪_𝒴 ⟶ 0` with
second map `π⁻ⁿ φ - 1` is exact. -/
theorem shortExact_ramifiedTwistShortComplex :
    (ramifiedTwistShortComplex P hI hπ hR h n).ShortExact :=
  shortExact_eigensheafShortComplex_sheafMap
    (φ := (ramifiedSpaYFrobeniusRingSheafedSpaceIso P hI hπ hR h).hom)
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) _
      (isColimitRamifiedQuotientRingSheafedSpaceCofork P hI hπ hR h))
    (by
      rw [PreAdicSpace.ringSheafedSpaceIso_hom_hom_base]
      exact nonwanderingSet_ramifiedSpaYFrobeniusIso_hom_base P hI hπ hR) _

end TauCeti.FarguesFontaine
