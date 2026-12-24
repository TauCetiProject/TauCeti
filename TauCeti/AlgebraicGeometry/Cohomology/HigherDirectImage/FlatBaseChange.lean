/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine

/-!
# Flat base change for higher direct images

Consider a cartesian square of schemes

```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```

with `f` quasi-compact and quasi-separated and `g` flat. This file proves that for every
quasi-coherent `𝒪_X`-module `M` and every `q`, the base change map
`TauCeti.AlgebraicGeometry.higherDirectImageBaseChange : g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an
isomorphism (`CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app`). No hypothesis on
`Y` or `Y'` is needed.

A morphism of sheaves is an isomorphism once it is bijective on the sections over the members of a
basis of opens. The affine opens `V` of `Y'` whose image lies in an affine open `U` of `Y` form a
basis, so it suffices to show that the map is bijective on the sections over such a `V`. Write
`A = Γ(Y, U)`, `B = Γ(Y', V)`, and `X_U = f⁻¹ U` and `W = f'⁻¹ V` for the open subschemes, so that
`W ⟶ X_U`, the restriction of `g'`, is the base change of `X_U` along the flat
`Spec B ⟶ Spec A`. The affine comparison theorem identifies bijectivity on sections over `V`
with bijectivity of the canonical cohomology comparison for the restricted square.
The latter follows from `TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange`.

## Main declarations

* `CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app`: **flat base change**, the base
  change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism for a cartesian square with
  flat `g`, quasi-compact quasi-separated `f` and quasi-coherent `M`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH).
* The base change map over an arbitrary base, on which the statement here rests, follows the
  approach of the Tau Ceti pull request
  [#45755](https://github.com/TauCetiProject/TauCeti/pull/45755) by Axel Delaval, Jie Xu and
  Shitan Xu (see `TauCeti.AlgebraicGeometry.higherDirectImageBaseChange`).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

section FlatBaseChange

variable (H : IsPullback g' f' f g) (q : ℕ) [Flat g] [QuasiCompact f] [QuasiSeparated f]
  (M : X.Modules) [M.IsQuasicoherent]

/-- On every affine open `V` of `Y'` lying over an affine open `U` of `Y`, the flat base change map
is bijective on sections. -/
private theorem bijective_higherDirectImageBaseChange_app_app {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    Function.Bijective (((higherDirectImageBaseChange H.w q).app M).app V) := by
  let : Algebra Γ(Y, U) Γ(Y', V) := (g.appLE U V hVU).hom.toAlgebra
  have : Module.Flat Γ(Y, U) Γ(Y', V) := HasRingHomProperty.appLE @Flat g ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  let := f.preimageOverAffineOpen hU
  let := f'.preimageOverAffineOpen hV
  have : CompactSpace (f ⁻¹ᵁ U) := isCompact_iff_compactSpace.mp (f.isCompact_preimage hU.isCompact)
  have : QuasiSeparatedSpace (f ⁻¹ᵁ U) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (f ⁻¹ᵁ U).isOpen).1
      (f.isQuasiSeparated_preimage hU.isQuasiSeparated)
  have hiff :=
    H.bijective_higherDirectImageBaseChange_app_app_iff_bijectiveCohomologyBaseChangeOfAffineOpens
      q M hU hV hVU
  exact hiff.mpr (bijective_cohomologyBaseChange (H.isPullback_resLE_preimage hU hV hVU) _ q)

/-- **Flat base change for higher direct images.** Let `g' ≫ f = f' ≫ g` be a cartesian square of
schemes with `g : Y' ⟶ Y` flat and `f : X ⟶ Y` quasi-compact and quasi-separated. For every
quasi-coherent `𝒪_X`-module `M` and every `q`, the base change map
`g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism. -/
theorem _root_.CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app :
    IsIso ((higherDirectImageBaseChange H.w q).app M) :=
  Scheme.Modules.Hom.isIso_of_isBasis _ g.isBasis_range_affineOpens_le_preimage fun V ↦
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_higherDirectImageBaseChange_app_app H q M
      V.val.2.property V.val.1.property V.property)

end FlatBaseChange

end TauCeti.AlgebraicGeometry
