/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor
import TauCeti.CategoryTheory.Comma.Over

/-!
# Base change of the ideal sheaf functor

The ideal sheaves on the two presentations of an iterated base change are identified by
pullback along the canonical comparison isomorphism.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

private def baseChangeIdealSheafEquiv (T : (Over S')ᵒᵖ) :
    (baseChangeIdealSheafFunctor (pullback.fst g f)).obj T ≃
      ((Over.map g).op ⋙ baseChangeIdealSheafFunctor f).obj T where
  toFun I := I.comap (pullbackRightPullbackFstIso g f T.unop.hom).inv
  invFun I := I.comap (pullbackRightPullbackFstIso g f T.unop.hom).hom
  left_inv I := by simp [← Scheme.IdealSheafData.comap_comp]
  right_inv I := by simp [← Scheme.IdealSheafData.comap_comp]

private theorem baseChangeIdealSheafEquiv_apply (T : (Over S')ᵒᵖ)
    (I : (baseChangeIdealSheafFunctor (pullback.fst g f)).obj T) :
    baseChangeIdealSheafEquiv f g T I =
      I.comap (pullbackRightPullbackFstIso g f T.unop.hom).inv := (rfl)

/-- Base change of a morphism identifies its ideal sheaf functor with the restriction of the
original ideal sheaf functor to test schemes over the new base. -/
def baseChangeIdealSheafFunctorIso : baseChangeIdealSheafFunctor (pullback.fst g f) ≅
    (Over.map g).op ⋙ baseChangeIdealSheafFunctor f :=
  NatIso.ofComponents (fun T ↦ (baseChangeIdealSheafEquiv f g T).toIso) (by
    intro T T' φ
    apply ConcreteCategory.hom_ext
    intro I
    simp only [types_comp_apply, Equiv.toIso_hom_hom_apply, Functor.comp_map,
      baseChangeIdealSheafEquiv_apply]
    rw [baseChangeIdealSheafFunctor_map_apply, baseChangeIdealSheafFunctor_map_apply]
    simp only [← Scheme.IdealSheafData.comap_comp, Functor.op_map, Quiver.Hom.unop_op]
    exact congrArg I.comap (Over.pullbackRightPullbackFstIso_inv_comp_pullback_map f g φ.unop))

/-- The forward comparison pulls back along the inverse ambient isomorphism. -/
@[simp↓]
theorem baseChangeIdealSheafFunctorIso_hom_app (T : Over S')
    (I : (baseChangeIdealSheafFunctor (pullback.fst g f)).obj (op T)) :
    (baseChangeIdealSheafFunctorIso f g).hom.app (op T) I =
      I.comap (pullbackRightPullbackFstIso g f T.hom).inv := (rfl)

/-- The inverse comparison pulls back along the forward ambient isomorphism. -/
@[simp↓]
theorem baseChangeIdealSheafFunctorIso_inv_app (T : Over S')
    (I : (baseChangeIdealSheafFunctor f).obj (op ((Over.map g).obj T))) :
    (baseChangeIdealSheafFunctorIso f g).inv.app (op T) I =
      I.comap (pullbackRightPullbackFstIso g f T.hom).hom := (rfl)

end TauCeti.AlgebraicGeometry
