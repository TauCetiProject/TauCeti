/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# The forgetful functor from commutative algebras preserves connected colimits

The forgetful functor `CommAlgCat k ⥤ CommRingCat` is, up to natural isomorphism, the forgetful
functor of the equivalent category of commutative rings under `k`. That functor preserves
connected colimits, so the forgetful functor from commutative algebras preserves them too; in
particular it preserves pushouts. It does not preserve binary coproducts: the coproduct of `A`
and `B` in `CommAlgCat k` is `A ⊗[k] B`, not `A ⊗[ℤ] B`.

## Main declarations

* `TauCeti.CommAlgCat.underForgetIsoForget₂`: the forgetful functor to rings factors through
  rings under `k`.
* `TauCeti.CommAlgCat.preservesColimitsOfShape_forget₂_of_isConnected`: the forgetful functor to
  commutative rings preserves connected colimits.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- The forgetful functor from commutative `k`-algebras to commutative rings is the forgetful
functor of rings under `k`, composed with the equivalence `commAlgCatEquivUnder`. -/
noncomputable def underForgetIsoForget₂ :
    (commAlgCatEquivUnder (CommRingCat.of k)).functor ⋙ Under.forget _ ≅
      forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    -- Both functors send `f` to the ring map underlying `f.hom` (`AlgHom.toUnder_right` and
    -- `CommAlgCat.forget₂_commRingCat_map`); the objects agree only up to the coercion of `k`
    -- to `CommRingCat.of k`, which blocks rewriting, so the elements are compared directly.
    ext a
    exact AlgHom.toUnder_right f.hom a

/-- The forgetful functor from commutative `k`-algebras to commutative rings preserves connected
colimits, in particular pushouts. -/
instance preservesColimitsOfShape_forget₂_of_isConnected {J : Type*} [Category* J]
    [IsConnected J] :
    PreservesColimitsOfShape J (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}) :=
  preservesColimitsOfShape_of_natIso (underForgetIsoForget₂ k)

end TauCeti.CommAlgCat
