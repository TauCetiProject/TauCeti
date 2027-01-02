/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Limits.HasLimits
public import TauCeti.CategoryTheory.Adjunction.Linear
public import TauCeti.CategoryTheory.Preadditive.FunctorCategory

/-!
# Limits of modules as linear Hom

The constant rank-one module represents the limit functor enriched in modules.
We use its universe lift so that the ring can be smaller than the diagram.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace CategoryTheory

/-- A limit in a linear category depends linearly on maps of diagrams. -/
instance Limits.lim_linear (R : Type*) [Semiring R] {J D : Type*} [Category* J] [Category* D]
    [Preadditive D] [Linear R D] [HasLimitsOfShape J D] : (lim (J := J) (C := D)).Linear R where
  map_smul {F G} α r := limit.hom_ext fun j ↦ by
    rw [limit.map_π, Linear.smul_comp, limit.map_π, NatTrans.app_smul, Linear.comp_smul]

variable (C : Type u) [Category.{v} C] (R : Type v) [CommRing R]
  [HasLimitsOfShape C (ModuleCat.{max u v} R)]

/-- Evaluation at one, after transposition by the constant-limit adjunction. -/
@[expose] def moduleLimitEquiv (F : C ⥤ ModuleCat.{max u v} R) :
    ((Functor.const C).obj (ModuleCat.of R (ULift.{u} R)) ⟶ F) ≃ₗ[R] ↑(limit F) :=
  (constLimAdj.homLinearEquiv R _ F).trans <|
    (ModuleCat.homLinearEquiv (S := R)).trans <|
    ((ULift.moduleEquiv (R := R) (M := R)).arrowCongr
      (LinearEquiv.refl R ↑(limit F))).trans <|
    LinearMap.ringLmapEquivSelf R R ↑(limit F)

theorem moduleLimitEquiv_apply (F : C ⥤ ModuleCat.{max u v} R)
    (g : (Functor.const C).obj (ModuleCat.of R (ULift.{u} R)) ⟶ F) :
    moduleLimitEquiv C R F g = (constLimAdj.homEquiv _ F g) (ULift.up 1) := by
  unfold moduleLimitEquiv
  simp only [LinearEquiv.trans_apply, Adjunction.homLinearEquiv_apply]
  rfl

/-- The module-valued limit is the linear covariant representable at the constant
rank-one module. -/
@[expose] def linearCoyonedaIsoModuleLimit :
    (linearCoyoneda R (C ⥤ ModuleCat.{max u v} R)).obj
      (op ((Functor.const C).obj (ModuleCat.of R (ULift.{u} R)))) ≅ lim :=
  NatIso.ofComponents (fun F ↦ (moduleLimitEquiv C R F).toModuleIso) (fun {F G} f ↦ by
    refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
    change moduleLimitEquiv C R G (g ≫ f) = lim.map f (moduleLimitEquiv C R F g)
    rw [moduleLimitEquiv_apply, moduleLimitEquiv_apply]
    exact ConcreteCategory.congr_hom (constLimAdj.homEquiv_naturality_right g f) (ULift.up 1))

end CategoryTheory
