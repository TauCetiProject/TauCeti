/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits

/-!
# Pullback of quasi-coherent modules preserves colimits

Pullback of modules along a morphism of schemes `f : X ⟶ Y` is left adjoint to direct image, so it
preserves colimits. Quasi-coherent modules are closed under small colimits in all modules, so the
pullback functor from the quasi-coherent modules on `Y` to those on `X` preserves small colimits
too. Direct image does not preserve quasi-coherence in general, so this functor is not shown to be
a left adjoint here. In particular pullback of quasi-coherent modules is right exact.

## Main declarations

* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesColimitsOfShape_toModules`: the inclusion
  of quasi-coherent modules into all modules preserves small colimits.
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesColimitsOfShape_pullback`: pullback of
  quasi-coherent modules preserves small colimits.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.QuasicoherentSheaf

open _root_.AlgebraicGeometry

universe w w' u

variable {J : Type w} [Category.{w'} J] [EssentiallySmall.{u} J]

/-- The category of quasi-coherent modules on a scheme has small colimits. -/
instance hasColimitsOfShape (X : Scheme.{u}) : HasColimitsOfShape J (QuasicoherentSheaf X) :=
  have : HasColimitsOfShape J (_root_.SheafOfModules X.ringCatSheaf) :=
    hasColimitsOfShape_of_essentiallySmall.{u} J _
  hasColimitsOfShape_of_closedUnderColimits _ _

/-- The inclusion of quasi-coherent modules into all modules preserves small colimits. -/
instance preservesColimitsOfShape_toModules (X : Scheme.{u}) :
    PreservesColimitsOfShape J (toModules X) :=
  have : HasColimitsOfShape J (_root_.SheafOfModules X.ringCatSheaf) :=
    hasColimitsOfShape_of_essentiallySmall.{u} J _
  inferInstanceAs (PreservesColimitsOfShape J
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)

/-- Pullback of quasi-coherent modules along a morphism of schemes preserves small colimits. -/
instance preservesColimitsOfShape_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesColimitsOfShape J (pullback f) :=
  have : PreservesColimitsOfShape J (pullback f ⋙ toModules X) :=
    preservesColimitsOfShape_of_natIso (pullbackCompιIso f).symm
  preservesColimitsOfShape_of_reflects_of_preserves (pullback f) (toModules X)

end TauCeti.AlgebraicGeometry.QuasicoherentSheaf
