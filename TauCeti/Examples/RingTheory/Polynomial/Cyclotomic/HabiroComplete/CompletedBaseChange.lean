/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompletedBaseChange.Monoidal
import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete.Laurent
import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete.Monoidal

/-!
# Checks for the completed base change of Habiro-complete objects

A ring homomorphism `φ : R → R'` induces a completed base change from the Habiro-complete objects of
`D(R[X])` to those of `D(R'[X])`. It is left adjoint to restriction of scalars, it sends the Habiro
completion of `R[X]` to that of `R'[X]`, it is compatible with composition, and it is a braided
monoidal functor for the completed tensor products. For `R' = 0` it is zero. The object
`R[X]/(X - 1)` comes from an object over the Laurent polynomials.
-/

universe w w' w'' u

open Polynomial CategoryTheory Limits DerivedCategory

namespace TauCeti.Examples

variable {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
  [HasDerivedCategory.{w} (ModuleCat.{u} R[X])] [HasDerivedCategory.{w'} (ModuleCat.{u} R'[X])]
  [HasDerivedCategory.{w''} (ModuleCat.{u} R''[X])] (φ : R →+* R') (ψ : R' →+* R'')

-- Completed base change along `R[X] → R'[X]` is left adjoint to restriction of scalars.
noncomputable example :
    completedBaseChangeAt.{w, w'} (mapRingHom φ) (xPowSubOneSubmonoid R)
        (xPowSubOneSubmonoid R') ⊣
      restrictScalarsDerivedCompleteAt (mapRingHom φ)
        ((map_mapRingHom_xPowSubOneSubmonoid φ).ge.trans Submonoid.le_toSubmonoid_saturation) :=
  completedBaseChangeAtAdj _ _

-- It sends the Habiro completion of `R[X]` to the Habiro completion of `R'[X]`.
noncomputable example :
    (completedBaseChangeAt.{w, w'} (mapRingHom φ) (xPowSubOneSubmonoid R)
        (xPowSubOneSubmonoid R')).obj
          ((reflector (derivedCompleteAt (xPowSubOneSubmonoid R)).ι).obj
            ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] R[X]))) ≅
      (reflector (derivedCompleteAt (xPowSubOneSubmonoid R')).ι).obj
        ((singleFunctor (ModuleCat.{u} R'[X]) 0).obj (.of R'[X] R'[X])) :=
  completedBaseChangeAtReflectorSelfIso _
    ((map_mapRingHom_xPowSubOneSubmonoid φ).ge.trans Submonoid.le_toSubmonoid_saturation)

-- Completed base changes along `R → R' → R''` compose.
noncomputable example :
    completedBaseChangeAt.{w, w''} ((mapRingHom ψ).comp (mapRingHom φ)) (xPowSubOneSubmonoid R)
        (xPowSubOneSubmonoid R'') ≅
      completedBaseChangeAt.{w, w'} (mapRingHom φ) (xPowSubOneSubmonoid R)
          (xPowSubOneSubmonoid R') ⋙
        completedBaseChangeAt (mapRingHom ψ) (xPowSubOneSubmonoid R') (xPowSubOneSubmonoid R'') :=
  completedBaseChangeAtComp _ _ _
    ((map_mapRingHom_xPowSubOneSubmonoid ψ).ge.trans Submonoid.le_toSubmonoid_saturation)

-- It is a braided monoidal functor for the completed tensor products of Habiro-complete objects.
noncomputable example :
    (completedBaseChangeAt.{w, w'} (mapRingHom φ) (xPowSubOneSubmonoid R) (xPowSubOneSubmonoid R') :
      (habiroComplete.{w} R).FullSubcategory ⥤ (habiroComplete.{w'} R').FullSubcategory).Braided :=
  completedBaseChangeAtBraided _
    ((map_mapRingHom_xPowSubOneSubmonoid φ).ge.trans Submonoid.le_toSubmonoid_saturation)

-- Its unit comparison is the isomorphism between the Habiro completions of `R[X]` and `R'[X]`.
example :
    Functor.LaxMonoidal.ε (completedBaseChangeAt.{w, w'} (mapRingHom φ) (xPowSubOneSubmonoid R)
        (xPowSubOneSubmonoid R')) =
      (completedBaseChangeAtReflectorSelfIso.{w, w'} (mapRingHom φ)
        ((map_mapRingHom_xPowSubOneSubmonoid φ).ge.trans
          Submonoid.le_toSubmonoid_saturation)).inv :=
  completedBaseChangeAt_ε _ _

-- The comparison for composites is monoidal.
example :
    NatTrans.IsMonoidal (completedBaseChangeAtComp.{w, w', w''} (mapRingHom φ) (mapRingHom ψ)
      (xPowSubOneSubmonoid R)
        ((map_mapRingHom_xPowSubOneSubmonoid ψ).ge.trans
          Submonoid.le_toSubmonoid_saturation)).hom :=
  inferInstance

-- For `R' = 0`, completed base change is zero.
example [Subsingleton R']
    (M : (derivedCompleteAt.{w} (xPowSubOneSubmonoid R)).FullSubcategory) :
    IsZero ((completedBaseChangeAt.{w, w'} (mapRingHom φ) (xPowSubOneSubmonoid R)
      (xPowSubOneSubmonoid R')).obj M).obj := by
  refine isZero_of_isZero_homology fun n ↦ ?_
  have := Module.subsingleton R'[X] ((homologyFunctor (ModuleCat.{u} R'[X]) n).obj
    ((completedBaseChangeAt.{w, w'} (mapRingHom φ) (xPowSubOneSubmonoid R)
      (xPowSubOneSubmonoid R')).obj M).obj)
  exact ModuleCat.isZero_of_subsingleton _

open LaurentPolynomial in
-- `R[X]/(X - 1)` is the restriction of an object of `D(R[T;T⁻¹])`.
example [HasDerivedCategory.{w'} (ModuleCat.{u} R[T;T⁻¹])] :
    ∃ N : DerivedCategory (ModuleCat.{u} R[T;T⁻¹]),
      Nonempty ((ModuleCat.restrictScalars (toLaurent : R[X] →+* R[T;T⁻¹])).mapDerivedCategory.obj N
        ≅ (singleFunctor (ModuleCat.{u} R[X]) 0).obj
          (.of R[X] (R[X] ⧸ Ideal.span {(X - 1 : R[X])}))) := by
  refine ((habiroComplete_iff_exists_laurent _).1 ?_).imp fun _ hN ↦ hN.2
  rw [habiroComplete_singleFunctor_iff]
  refine .of_smul_eq_zero one_pos fun y ↦ ?_
  induction y using Submodule.Quotient.induction_on with
  | H p =>
    rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end TauCeti.Examples
