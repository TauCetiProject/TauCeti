/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Ring.Shrink
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# Finite presentability in the category of modules over a ring

Via the one-object preadditive category of a ring, finite presentation by generators and
relations agrees with preservation of filtered colimits by the covariant Hom functor. For a ring
that is small in the universe of the modules, restriction of scalars along `Shrink.ringEquiv`
reduces to the case of a ring in that universe.
-/

public section

universe v u

open CategoryTheory TauCeti

namespace ModuleCat

/-- Finite presentation is invariant under restriction of scalars along a ring isomorphism. -/
private theorem finitePresentation_restrictScalars_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (M : ModuleCat.{v} S) :
    Module.FinitePresentation R ((restrictScalars e.toRingHom).obj M) ↔
      Module.FinitePresentation S M := by
  let P := (restrictScalars e.toRingHom).obj M
  constructor
  · intro
    let : Module R S := Module.compHom S e.toRingHom
    have : IsScalarTower R S S := ⟨fun r s s' ↦ mul_assoc (e r) s s'⟩
    have : IsScalarTower R S P := ⟨fun r s m ↦ mul_smul (e r) s (show M from m)⟩
    let f : R →ₗ[R] S := { toFun := e, map_add' := map_add e, map_smul' := map_mul e }
    have : Module.Finite R S := .of_surjective f e.surjective
    exact .of_restrictScalars_finitePresentation R S P
  · intro h
    have : Module.FinitePresentation S P := h
    let : Module S R := Module.compHom R e.symm.toRingHom
    have : IsScalarTower S R R := ⟨fun s r r' ↦ mul_assoc (e.symm s) r r'⟩
    have : IsScalarTower S R P := ⟨fun s r m ↦ by
      change e (e.symm s * r) • (show M from m) = s • e r • (show M from m)
      rw [map_mul, e.apply_symm_apply, mul_smul]⟩
    let f : S →ₗ[S] R :=
      { toFun := e.symm, map_add' := map_add e.symm, map_smul' := map_mul e.symm }
    have : Module.Finite S R := .of_surjective f e.symm.surjective
    exact .of_restrictScalars_finitePresentation S R P

/-- The comparison for a ring in the universe of its modules. -/
private theorem finitePresentation_iff_isFinitelyPresentable_self {A : Type u} [Ring A]
    (M : ModuleCat.{u} A) :
    Module.FinitePresentation A M ↔ IsFinitelyPresentable.{u} M := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact (isFinitelyPresentedFunctor_moduleCatEquivModCat_iff M).symm.trans
    (ModCat.isFinitelyPresentedFunctor_iff_isFinitelyPresentable.trans
      (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0
        (moduleCatEquivModCat A).functor))

/-- A left module over a ring is finitely presented if and only if it is finitely presentable
in the module category, whenever the ring is small in the universe of the modules. -/
theorem finitePresentation_iff_isFinitelyPresentable {A : Type u} [Ring A] [Small.{v} A]
    (M : ModuleCat.{v} A) :
    Module.FinitePresentation A M ↔ IsFinitelyPresentable.{v} M := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  let e := Shrink.ringEquiv.{v} A
  exact (finitePresentation_restrictScalars_iff e M).symm.trans
    ((finitePresentation_iff_isFinitelyPresentable_self _).trans
      (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0 (restrictScalars e.toRingHom)))

end ModuleCat
