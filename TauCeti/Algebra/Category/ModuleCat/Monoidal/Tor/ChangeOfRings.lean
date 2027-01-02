/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Flat.Homology
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Homology.BalancedTor.Commutative
import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp

/-!
# `Tor` and extension of scalars

Let `f : R →+* S` be a homomorphism of commutative rings. Extension of scalars along `f`, followed
by restriction of scalars back to `R`, is the tensor product with `S` viewed as an `R`-module
(`ModuleCat.extendScalarsCompRestrictScalarsIso`). Restriction of scalars is exact, so it commutes
with left derived functors (`CategoryTheory.Functor.leftDerivedCompIso`). Hence the `n`-th left
derived functor of extension of scalars, restricted to `R`, is `Tor_n^R(-, S)`
(`TauCeti.leftDerivedExtendScalarsIsoTor`): the left derived functor of `- ⊗ S` is `Tor'`, which
agrees with Mathlib's `Tor` by the balance of `Tor` (`TauCeti.torIsoTor'`).

If `D` is a flat `R`-module, then `- ⊗ D` is exact, and the same argument gives
`Tor_n^R(N, C) ⊗ D ≅ Tor_n^R(N, C ⊗ D)` (`TauCeti.torFlipCompTensorRightIso`). For `D` a
localization of `R` this says that `Tor` commutes with localization.

## Main definitions

* `TauCeti.leftDerivedExtendScalarsIsoTor`: restricted to `R`, the left derived functors of
  extension of scalars are `Tor_n^R(-, S)`.
* `TauCeti.torFlipCompTensorRightIso`: `Tor_n^R(-, C) ⊗ D ≅ Tor_n^R(-, C ⊗ D)` for `D` flat.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- **The left derived functors of extension of scalars are `Tor`.** After restriction of scalars to
`R`, the `n`-th left derived functor of extension of scalars along `f : R →+* S` is
`Tor_n^R(-, S)`. -/
def leftDerivedExtendScalarsIsoTor (n : ℕ) :
    (ModuleCat.extendScalars.{u, u, u} f).leftDerived n ⋙ ModuleCat.restrictScalars.{u} f ≅
      (Tor (ModuleCat.{u} R) n).flip.obj
        ((ModuleCat.restrictScalars.{u} f).obj (ModuleCat.of S S)) :=
  -- The unit `𝟙_ (ModuleCat S)` is `ModuleCat.of S S` by definition.
  Functor.leftDerivedCompIso _ _ _ (ModuleCat.extendScalarsCompRestrictScalarsIso f ≪≫
      BraidedCategory.tensorLeftIsoTensorRight _) n ≪≫
    ((flipFunctor _ _ _).mapIso (torIsoTor' R n)).symm.app _

/-- **`Tor` commutes with flat tensor products.** For a flat `R`-module `D`, there is an isomorphism
`Tor_n^R(N, C) ⊗ D ≅ Tor_n^R(N, C ⊗ D)`, natural in `N`. -/
def torFlipCompTensorRightIso (C D : ModuleCat.{u} R) [Module.Flat R D] (n : ℕ) :
    (Tor (ModuleCat.{u} R) n).flip.obj C ⋙ tensorRight D ≅
      (Tor (ModuleCat.{u} R) n).flip.obj (C ⊗ D) :=
  let e := (flipFunctor _ _ _).mapIso (torIsoTor' R n)
  Functor.isoWhiskerRight (e.app C) _ ≪≫
    Functor.leftDerivedCompIso (tensorRight C) (tensorRight D) _ (tensorRightTensor C D).symm n ≪≫
    (e.app (C ⊗ D)).symm

end TauCeti
