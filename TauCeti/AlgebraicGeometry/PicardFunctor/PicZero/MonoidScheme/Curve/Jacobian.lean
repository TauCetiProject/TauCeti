/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Curve.Pullback
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian

/-!
# Comparing pullback into the Jacobian and the degree-zero Picard component

Transporting the curve pullback map along `jacobian_toOver` identifies the maps into
the Jacobian and into the degree-zero Picard component.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

/-- Identifying the Jacobian with the degree-zero component carries the pullback map
to the same map represented by that component. -/
@[reassoc]
theorem picardZeroPullbackMap_comp_jacobian_toOver {l : Type u} [Field l]
    {Z : Scheme.{u}} {q : Z ⟶ Spec (.of l)}
    [IsProper q] [SmoothOfRelativeDimension 1 q] [GeometricallyConnected q]
    {B F : Over (Spec (.of l))} [MonObj B] [IsLocallyNoetherian F.left]
    [PreconnectedSpace F.left] (j : Over.mk q ⟶ B)
    (hF : (rigidifiedPicardZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy F) :
    hF.picardZeroPullbackMap j (jacobianRepresentableBy q) ≫ eqToHom (jacobian_toOver q) =
      hF.picardZeroPullbackMap j (picardComponentZeroRepresentableBy q) := by
  apply (picardComponentZeroRepresentableBy q).homEquiv.injective
  rw [← jacobianRepresentableBy_homEquiv, Functor.RepresentableBy.homEquiv_picardZeroPullbackMap,
    Functor.RepresentableBy.homEquiv_picardZeroPullbackMap]

end TauCeti.GroupScheme
