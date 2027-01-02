/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars of finitely generated modules

Extension of scalars `ModuleCat.extendScalars f` along a homomorphism `f : R →+* S` of commutative
rings preserves finitely generated modules. So it restricts to a functor from finitely generated
`R`-modules to finitely generated `S`-modules. This file defines this functor and compares it with
`ModuleCat.extendScalars f`. Extension of scalars of matrix factorizations,
`TauCeti.MatrixFactorization.baseChangeFunctor`, applies it to both modules and to both
differentials.

## Main definitions

* `RingHom.finiteModulesExtendScalars`: extension of scalars of finitely generated modules.
* `RingHom.finiteModulesExtendScalarsCompιIso`: on underlying modules it is
  `ModuleCat.extendScalars f`.

## Main results

* `RingHom.finiteModulesExtendScalars_additive`: the functor is additive.
* `RingHom.finiteModulesExtendScalars_map_smul`: on morphisms it is semilinear along `f`.
-/

public section

open CategoryTheory

universe u₁ u₂ v

/-- **Extension of scalars of finitely generated modules** along `f : R →+* S`: the restriction of
`ModuleCat.extendScalars f`.

For finitely generated projective modules, `RingHom.finiteProjectiveModulesExtendScalars` also
covers noncommutative rings, through `TauCeti.BalancedExtension.functor`. The present
functor is built on `ModuleCat.extendScalars`, which is for commutative rings. -/
-- Reducible, so that the lemmas on `ObjectProperty.lift` apply without unfolding.
noncomputable abbrev RingHom.finiteModulesExtendScalars {R : Type u₁} {S : Type u₂} [CommRing R]
    [CommRing S] (f : R →+* S) : FGModuleCat.{v} R ⥤ FGModuleCat.{max v u₂} S :=
  (ModuleCat.isFG S).lift ((ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars f)
    fun M ↦ @ModuleCat.finite_extendScalars_obj R S _ _ f M.obj M.property

/-- The underlying module of the extension of scalars of a finitely generated module is its
extension of scalars by `ModuleCat.extendScalars f`, naturally in the module. -/
noncomputable def RingHom.finiteModulesExtendScalarsCompιIso {R : Type u₁} {S : Type u₂}
    [CommRing R] [CommRing S] (f : R →+* S) :
    finiteModulesExtendScalars.{u₁, u₂, v} f ⋙ (ModuleCat.isFG S).ι ≅
      (ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars f :=
  ObjectProperty.liftCompιIso _ _ _

/-- The components of `RingHom.finiteModulesExtendScalarsCompιIso` are identities. -/
@[simp]
theorem RingHom.finiteModulesExtendScalarsCompιIso_hom_app {R : Type u₁} {S : Type u₂}
    [CommRing R] [CommRing S] (f : R →+* S) (M : FGModuleCat.{v} R) :
    (finiteModulesExtendScalarsCompιIso.{u₁, u₂, v} f).hom.app M = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of `RingHom.finiteModulesExtendScalarsCompιIso` are
identities. -/
@[simp]
theorem RingHom.finiteModulesExtendScalarsCompιIso_inv_app {R : Type u₁} {S : Type u₂}
    [CommRing R] [CommRing S] (f : R →+* S) (M : FGModuleCat.{v} R) :
    (finiteModulesExtendScalarsCompιIso.{u₁, u₂, v} f).inv.app M = 𝟙 _ :=
  (rfl)

/-- Extension of scalars of finitely generated modules is additive. -/
instance RingHom.finiteModulesExtendScalars_additive {R : Type u₁} {S : Type u₂} [CommRing R]
    [CommRing S] (f : R →+* S) : (finiteModulesExtendScalars.{u₁, u₂, v} f).Additive :=
  -- Instance search does not find additivity of `ObjectProperty.lift` here, so it is read off the
  -- composite with the faithful inclusion.
  have := Functor.additive_of_iso (finiteModulesExtendScalarsCompιIso.{u₁, u₂, v} f).symm
  Functor.additive_of_comp_faithful _ (ModuleCat.isFG S).ι

/-- Extension of scalars of a finitely generated module morphism is semilinear along `f`. -/
@[simp]
theorem RingHom.finiteModulesExtendScalars_map_smul {R : Type u₁} {S : Type u₂} [CommRing R]
    [CommRing S] (f : R →+* S) {M N : FGModuleCat.{v} R} (r : R) (g : M ⟶ N) :
    (finiteModulesExtendScalars.{u₁, u₂, v} f).map (r • g) =
      f r • (finiteModulesExtendScalars.{u₁, u₂, v} f).map g :=
  ObjectProperty.hom_ext _ (ModuleCat.extendScalars_map_smul f r g.hom)
