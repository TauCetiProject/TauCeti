/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Ring.Shrink
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable

/-!
# Finite presentability in the category of modules over a ring

For a ring small in the universe of its modules, a module is finitely presentable as an object
of `ModuleCat` exactly when it has a finite module presentation. After shrinking the ring,
the equivalence with modules over a one-object preadditive category identifies the two notions.

Finite presentability is invariant under equivalences of categories, so it also identifies
finitely presented right modules over a ring `A` with the covariant functors on `SingleObj Aᵐᵒᵖ`
presented by finite sums of representables
(`ModuleCat.isFinitelyPresentedFunctor_moduleCatMulOppositeEquivModCatOp_iff`).
-/

public section

universe v u

open CategoryTheory TauCeti

namespace ModuleCat

variable {A : Type u} [Ring A]

/-- If the coefficient ring is small in the carrier universe of its modules, finite
presentability of a left module is equivalent to finite presentation over the ring. -/
theorem isFinitelyPresentable_iff_finitePresentation [Small.{v} A] (M : ModuleCat.{v} A) :
    IsFinitelyPresentable.{v} M ↔ Module.FinitePresentation A M := by
  let e := Shrink.ringEquiv.{v} (α := A)
  let E := restrictScalarsEquivalenceOfRingEquiv.{v} e
  let N := E.functor.obj M
  let F := (moduleCatEquivModCat (Shrink.{v} A)).functor
  have := Cardinal.fact_isRegular_aleph0.{v}
  refine (isCardinalPresentable_iff_of_isEquivalence M Cardinal.aleph0 E.functor).symm.trans
    ((isCardinalPresentable_iff_of_isEquivalence N Cardinal.aleph0 F).symm.trans
      ((TauCeti.ModCat.isFinitelyPresentable_iff_isFinitelyPresentedFunctor (F.obj N)).trans
        ((isFinitelyPresentedFunctor_moduleCatEquivModCat_iff N).trans ?_)))
  -- Both directions of `E` use the scalar action from `Module.compHom`.
  constructor
  · intro hN
    exact (E.unitIso.app M).toLinearEquiv.finitePresentation_iff.mpr
      (Module.FinitePresentation.restrictScalars_of_ringEquiv (M := N) e.symm)
  · intro hM
    exact Module.FinitePresentation.restrictScalars_of_ringEquiv (M := M) e

/-- **Transfer of finite presentation for right modules**: a right `A`-module is finitely
presented exactly when the corresponding covariant module over `SingleObj Aᵐᵒᵖ` is the cokernel
of a morphism between finite sums of representable functors. -/
theorem isFinitelyPresentedFunctor_moduleCatMulOppositeEquivModCatOp_iff
    (N : ModuleCat.{u} Aᵐᵒᵖ) :
    IsFinitelyPresentedFunctor ((moduleCatMulOppositeEquivModCatOp A).functor.obj N).obj ↔
      Module.FinitePresentation Aᵐᵒᵖ N := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  exact (TauCeti.ModCat.isFinitelyPresentable_iff_isFinitelyPresentedFunctor _).symm.trans
    ((isCardinalPresentable_iff_of_isEquivalence N Cardinal.aleph0
      (moduleCatMulOppositeEquivModCatOp A).functor).trans
      (isFinitelyPresentable_iff_finitePresentation N))

end ModuleCat
