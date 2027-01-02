/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Limits

/-!
# Flat pullback of quasi-coherent modules preserves finite limits

Pullback of modules along a flat morphism of schemes preserves finite limits, and so does the
inclusion of quasi-coherent modules into all modules. Hence pullback of quasi-coherent modules along
a flat morphism preserves finite limits.

## Main declarations

* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesFiniteLimits_pullback_of_flat`: pullback of
  quasi-coherent modules along a flat morphism of schemes is left exact.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.QuasicoherentSheaf

open _root_.AlgebraicGeometry

universe u

/-- Pullback of quasi-coherent modules along a flat morphism of schemes preserves finite limits. -/
instance preservesFiniteLimits_pullback_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    PreservesFiniteLimits (pullback f) :=
  have : PreservesFiniteLimits (pullback f ⋙ toModules X) :=
    preservesFiniteLimits_of_natIso (pullbackCompιIso f).symm
  preservesFiniteLimits_of_reflects_of_preserves (pullback f) (toModules X)

end TauCeti.AlgebraicGeometry.QuasicoherentSheaf
