/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Cohomology
public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Ramified.Twist

/-!
# The Frobenius complex of the twists on the Fargues–Fontaine curve

Let `q : 𝒴 ⟶ X` be the quotient by Frobenius `φ` that defines the Fargues–Fontaine curve, for
ramified Witt vectors with uniformizer `π`. The twist `𝒪(n)` is the sheaf of functions `f` on `𝒴`
with `φ f = πⁿ f`. It is the line bundle descended from `𝒪_𝒴` with the semilinear automorphism
`φₙ = π⁻ⁿ φ`. This file shows that there is a short exact sequence

```text
0 ⟶ 𝒪(n) ⟶ q_* 𝒪_𝒴 ⟶ q_* 𝒪_𝒴 ⟶ 0
```

of sheaves of `𝒪_X`-modules with second map `φₙ - 1`. It deduces that over an open `U` of `X`, for
instance `U = X`, the cohomology of `𝒪(n)` is that of the two-term complex

```text
𝒪_𝒴(q⁻¹ U) --(φₙ - 1)--> 𝒪_𝒴(q⁻¹ U)
```

in degrees `0` and `1`, provided that `𝒪_𝒴` has no higher cohomology on `q⁻¹ U` and on the preimages
of the members of a basis of `X`. The comparison is linear over every commutative ring that maps to
the global functions on `X`. It is not linear over `𝒪_𝒴`, since `φₙ` is not.

As in `TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Ramified.Twist`, that `𝒪_𝒴` is a sheaf is
a hypothesis, and so is the vanishing of its higher cohomology.

## Main definitions

* `TauCeti.FarguesFontaine.ramifiedTwistShortComplex`: the complex `𝒪(n) ⟶ q_* 𝒪_𝒴 ⟶ q_* 𝒪_𝒴`.
* `TauCeti.FarguesFontaine.ramifiedTwistCohomologyIso`: the cohomology of `𝒪(n)` is that of the
  two-term complex of `φₙ - 1`.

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

/-- **The cohomology of `𝒪(n)` by the Frobenius complex.** If `𝒪_𝒴` has no cohomology in positive
degrees on `q⁻¹ U` and on the preimages of the members of a basis of `X`, then the cohomology of
`𝒪(n)` over `U` in degree `i` is that of `𝒪_𝒴(q⁻¹ U) --(π⁻ⁿ φ - 1)--> 𝒪_𝒴(q⁻¹ U)` in degrees `0` and
`1`, linearly over every commutative ring `k` mapping to the global functions on `X`. -/
def ramifiedTwistCohomologyIso {k : Type v} [CommRing k]
    (f : k →+* (ringCatSheaf (ramifiedSpaXRingSheafedSpace P hI hπ hR h).sheaf).obj.obj (op ⊤))
    {𝓑 : Set (Opens (ramifiedSpaXRingSheafedSpace P hI hπ hR h))} (h𝓑 : Opens.IsBasis 𝓑)
    (hY : ∀ V ∈ 𝓑, ∀ i : ℕ, Subsingleton (Sheaf.H'.{v} ((_root_.SheafOfModules.toSheaf _).obj
      (_root_.SheafOfModules.unit.{v} (ringCatSheaf (ramifiedSpaYRingSheafedSpace P hI h).sheaf)))
        (i + 1) ((Opens.map (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h).hom.base).obj V)))
    (U : Opens (ramifiedSpaXRingSheafedSpace P hI hπ hR h))
    (hU : ∀ i : ℕ, Subsingleton (Sheaf.H'.{v} ((_root_.SheafOfModules.toSheaf _).obj
      (_root_.SheafOfModules.unit.{v} (ringCatSheaf (ramifiedSpaYRingSheafedSpace P hI h).sheaf)))
        (i + 1) ((Opens.map (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h).hom.base).obj U)))
    (i : ℕ) :
    ((Sheaf.sectionsEnd (scaledEndOver.{v}
        (sheafMap (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h))
        (ramifiedPushforwardFrobenius P hI hπ hR h)
        (isFixedSubsheaf_ramifiedPushforwardFrobenius P hI hπ hR h).comp_eq isTerminalTop
        (ramifiedSpaXUniformizer P hI hπ hR h ^ n) f) U).subOneComplex
          (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology i ≅
      ModuleCat.of k (((sheafCompose _ (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})).obj
        ((restrictToGlobalScalars isTerminalTop f).obj
          (ramifiedTwist P hI hπ hR h n))).H'.{v} i U) :=
  eigensheafCohomologyIso _ _ _ isTerminalTop _ f
    (shortExact_ramifiedTwistShortComplex P hI hπ hR h n) U
    (subsingleton_H'_restrictedUnit_sheafMap h𝓑 hY hU) i

end TauCeti.FarguesFontaine
