/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Cohomology of a flat base change to an affine scheme

Consider a cartesian square of schemes

```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```

with `f` quasi-compact and quasi-separated, `g` flat and `Y'` affine. For a quasi-coherent
`𝒪_X`-module `M`, the cohomology `Hⁿ(X', g'^* M)` is the group of global sections of
`g^* Rⁿ f_* M` (`CategoryTheory.IsPullback.cohomologyPullbackAddEquiv`): over the affine scheme
`Y'` it is the group of global sections of `Rⁿ f'_* g'^* M`, and flat base change
(`CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app`) identifies that module with
`g^* Rⁿ f_* M`. In particular `Hⁿ(X', g'^* M)` vanishes when `Rⁿ f_* M` does
(`CategoryTheory.IsPullback.subsingleton_cohomology_pullback_of_isZero`). For the base change of
`f` to the spectrum of a local ring of `Y`, this computes the cohomology of the base change from
the stalk of `Rⁿ f_* M`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace CategoryTheory.IsPullback

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  (H : IsPullback g' f' f g) [Flat g] [QuasiCompact f] [QuasiSeparated f] [IsAffine Y']
  (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)

/-- **Cohomology of a flat base change to an affine scheme.** For a cartesian square with `g` flat,
`f` quasi-compact and quasi-separated and affine `Y'`, the cohomology `Hⁿ(X', g'^* M)` of a
quasi-coherent `M` is the group of global sections of the pullback `g^* Rⁿ f_* M` of its higher
direct image: the global sections of `Rⁿ f'_* g'^* M` over the affine `Y'`, identified with
`g^* Rⁿ f_* M` by flat base change. -/
def cohomologyPullbackAddEquiv :
    Cohomology ((Scheme.Modules.pullback g').obj M) n ≃+
      Γ((Scheme.Modules.pullback g).obj ((f.higherDirectImage n).obj M), ⊤) :=
  have := H.isIso_higherDirectImageBaseChange_app n M
  have : QuasiCompact f' := MorphismProperty.of_isPullback H ‹_›
  have : QuasiSeparated f' := MorphismProperty.of_isPullback H ‹_›
  (cohomologyOnTopIso _ n).addCommGroupIsoToAddEquiv.symm.trans <|
    (f'.higherDirectImageSectionsAddEquiv _ n (isAffineOpen_top Y')).trans
      (((Scheme.Modules.toPresheaf Y').mapIso
        (asIso ((higherDirectImageBaseChange H.w n).app M))).app
          (Opposite.op ⊤)).addCommGroupIsoToAddEquiv.symm

include H in
/-- **Vanishing of higher direct images passes to flat base changes to affine schemes.** If
`Rⁿ f_* M = 0`, then `Hⁿ(X', g'^* M) = 0` for every cartesian square with `g` flat, `f`
quasi-compact and quasi-separated and affine `Y'`. -/
theorem subsingleton_cohomology_pullback_of_isZero
    (hM : IsZero ((f.higherDirectImage n).obj M)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g').obj M) n) :=
  have : Subsingleton Γ((Scheme.Modules.pullback g).obj ((f.higherDirectImage n).obj M), ⊤) :=
    AddCommGrpCat.subsingleton_of_isZero
      (((Scheme.Modules.toPresheaf Y').map_isZero
        ((Scheme.Modules.pullback g).map_isZero hM)).obj (Opposite.op ⊤))
  (H.cohomologyPullbackAddEquiv M n).injective.subsingleton

end CategoryTheory.IsPullback
