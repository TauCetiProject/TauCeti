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
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Ring.Shrink
import TauCeti.Algebra.Category.ModuleCat.Noetherian
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree
import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
import TauCeti.CategoryTheory.Subobject.Equivalence

/-!
# Finite presentability in the category of modules over a ring

For a ring small in the universe of its modules, a module is finitely presentable as an object
of `ModuleCat` exactly when it has a finite module presentation. After shrinking the ring,
the equivalence with modules over a one-object preadditive category identifies the two notions.

Finite presentability is invariant under equivalences of categories, so it also identifies
finitely presented right modules over a ring `A` with the covariant functors on `SingleObj Aᵐᵒᵖ`
presented by finite sums of representables
(`ModuleCat.isFinitelyPresentedFunctor_moduleCatMulOppositeEquivModCatOp_iff`).

For a ring `A` small in a universe `v`, the equivalence `TauCeti.moduleCatEquivModCatSmallModel A`
between left `A`-modules in `v` and modules over the small model of `SingleObj Aᵐᵒᵖ` identifies the
finitely generated projective modules on both sides
(`ModuleCat.proj_moduleCatEquivModCatSmallModel_functor_obj_iff`). Since the representable modules
over the small model are finitely generated projective, they correspond to finitely generated left
`A`-modules (`ModuleCat.finite_moduleCatEquivModCatSmallModel_inverse_obj_yoneda`), so they are
Noetherian objects when `A` is left Noetherian; this is what makes the results on modules over
preadditive categories whose representables are Noetherian apply to left modules over a left
Noetherian ring.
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

open scoped SmallModel

/-- **Transfer of finitely generated projectivity**: a left `A`-module, in a universe `v` in which
`A` is small, is projective and finitely generated exactly when the corresponding module over the
small model of `SingleObj Aᵐᵒᵖ` is a finitely generated projective module. -/
theorem proj_moduleCatEquivModCatSmallModel_functor_obj_iff [Small.{v} A] (M : ModuleCat.{v} A) :
    ModCat.proj _ ((moduleCatEquivModCatSmallModel A).functor.obj M) ↔
      Module.Projective A M ∧ Module.Finite A M := by
  have := Cardinal.fact_isRegular_aleph0.{v}
  let E := moduleCatEquivModCatSmallModel.{v} A
  refine ModCat.proj_iff_projective_and_isFinitelyPresentable.trans <|
    (and_congr (E.map_projective_iff M) ((isCardinalPresentable_iff_of_isEquivalence M _
      E.functor).trans (isFinitelyPresentable_iff_finitePresentation M))).trans ?_
  exact ⟨fun ⟨_, _⟩ ↦ ⟨M.projective_of_module_projective, inferInstance⟩,
    fun ⟨_, _⟩ ↦ ⟨M.projective_of_categoryTheory_projective,
      Module.finitePresentation_of_projective A M⟩⟩

/-- The left `A`-module corresponding to a representable module over the small model of
`SingleObj Aᵐᵒᵖ` is finitely generated. -/
theorem finite_moduleCatEquivModCatSmallModel_inverse_obj_yoneda [Small.{v} A]
    (X : SmallModel.{v} (SingleObj Aᵐᵒᵖ)) :
    Module.Finite A ((moduleCatEquivModCatSmallModel A).inverse.obj ((ModCat.yoneda _).obj X)) :=
  ((proj_moduleCatEquivModCatSmallModel_functor_obj_iff _).1 <| (ModCat.proj _).prop_of_iso
    ((moduleCatEquivModCatSmallModel A).counitIso.app _).symm
    (ModCat.proj_of_isFiniteFree (ModCat.isFiniteFree_yoneda_obj X))).2

end ModuleCat

namespace TauCeti.ModCat

open scoped SmallModel

variable {A : Type u} [Ring A] [Small.{v} A] [IsNoetherianRing A]

/-- Over a left Noetherian ring `A`, the representable modules over the small model of
`SingleObj Aᵐᵒᵖ` are Noetherian objects: they correspond to finitely generated left `A`-modules. -/
instance (X : SmallModel.{v} (SingleObj Aᵐᵒᵖ)) :
    IsNoetherianObject ((yoneda (SmallModel.{v} (SingleObj Aᵐᵒᵖ))).obj X) := by
  let E := moduleCatEquivModCatSmallModel.{v} A
  have := ModuleCat.finite_moduleCatEquivModCatSmallModel_inverse_obj_yoneda (A := A) X
  exact (E.symm.isNoetherianObject_functor_obj_iff _).1
    ((ModuleCat.isNoetherianObject_iff (E.inverse.obj _)).2 inferInstance)

end TauCeti.ModCat
