/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.Limits.Affine.SpreadOut

/-!
# Descent of affine finitely presented schemes

An affine scheme of finite presentation over a cofiltered limit of affine schemes
is the base change of an affine scheme of finite presentation at a finite stage.
The proof reduces to descent of finitely presented algebras along filtered
colimits of commutative rings.

Reference: The Stacks Project, Lemma 32.10.1 (Tag 01ZM).
-/

public section

universe schemeUniverse

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {Index : Type schemeUniverse} [Category.{schemeUniverse} Index]
  (diagram : Index ⥤ Scheme.{schemeUniverse}) (cone : Cone diagram) (limit : IsLimit cone)

include limit in
/-- An affine scheme of finite presentation over a cofiltered limit of affine
schemes is obtained by base change from a finitely presented affine stage. -/
lemma _root_.CategoryTheory.Functor.exists_isPullback_of_locallyOfFinitePresentation_of_isAffine
    [IsCofiltered Index]
    [∀ index, IsAffine (diagram.obj index)]
    {sourceScheme : Scheme.{schemeUniverse}} [IsAffine sourceScheme]
    (sourceMap : sourceScheme ⟶ cone.pt) [LocallyOfFinitePresentation sourceMap] :
    ∃ (stage : Index) (stageScheme : Scheme.{schemeUniverse}) (_ : IsAffine stageScheme)
      (stageMap : stageScheme ⟶ diagram.obj stage) (_ : LocallyOfFinitePresentation stageMap)
      (comparison : sourceScheme ⟶ stageScheme),
      IsPullback comparison sourceMap stageMap (cone.π.app stage) :=
  diagram.exists_isPullback_of_hasRingHomProperty_of_isAffine cone limit
    (@LocallyOfFinitePresentation) sourceMap inferInstance

end AlgebraicGeometry
