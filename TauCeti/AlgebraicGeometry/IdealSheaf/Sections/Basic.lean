/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

/-!
# Restriction of sections to a closed subscheme

Base change of ambient sections followed by restriction to a closed subscheme gives a
comparison to the direct image of the restricted coefficients.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {S T P P' : Scheme.{u}} {p : P ⟶ S} {g : T ⟶ S} {p' : P' ⟶ T} {g' : P' ⟶ P}
  (H : IsPullback g' p' p g) (I : P'.IdealSheafData)

/-- Sections of an ambient module sheaf pull back to the ambient family, then restrict to the
closed family. The target is the direct image of the restricted sheaf. -/
def closedFamilySectionRestriction (M : P.Modules) :
    (Scheme.Modules.pullback g).obj ((pushforward p).obj M) ⟶
      (pushforward (I.subschemeι ≫ p')).obj
        ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback g').obj M)) :=
  (pushforwardBaseChange H.toCommSq).app M ≫
    (pushforward p').map ((pullbackPushforwardAdjunction I.subschemeι).unit.app
      ((Scheme.Modules.pullback g').obj M)) ≫
    (pushforwardComp I.subschemeι p').hom.app _

/-- Restriction is base change, followed by the pushed-forward unit and the pushforward
composition comparison. -/
theorem closedFamilySectionRestriction_def (M : P.Modules) :
    I.closedFamilySectionRestriction H M = (pushforwardBaseChange H.toCommSq).app M ≫
      (pushforward p').map ((pullbackPushforwardAdjunction I.subschemeι).unit.app
        ((Scheme.Modules.pullback g').obj M)) ≫
      (pushforwardComp I.subschemeι p').hom.app _ := (rfl)

end AlgebraicGeometry.Scheme.IdealSheafData
