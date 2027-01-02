/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre

import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Flat pullback of quasi-coherent modules is exact

Quasi-coherent modules on a scheme are closed under finite limits in all modules, so their category
has finite limits and the inclusion into all modules preserves them. Pullback of modules along a
flat morphism of schemes preserves finite limits, hence so does pullback of quasi-coherent modules.

## Main declarations

* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.hasFiniteLimits` and
  `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesFiniteLimits_toModules`.
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesFiniteLimits_pullback_of_flat`: pullback of
  quasi-coherent modules along a flat morphism of schemes is left exact.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.QuasicoherentSheaf

open _root_.AlgebraicGeometry

universe u

/-- The category of quasi-coherent modules on a scheme has finite limits. -/
instance hasFiniteLimits (X : Scheme.{u}) : HasFiniteLimits (QuasicoherentSheaf X) :=
  have : HasEqualizers (QuasicoherentSheaf X) := Preadditive.hasEqualizers_of_hasKernels
  hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- The inclusion of quasi-coherent modules into all modules preserves finite limits. -/
instance preservesFiniteLimits_toModules (X : Scheme.{u}) : PreservesFiniteLimits (toModules X) :=
  inferInstanceAs (PreservesFiniteLimits (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)

/-- Pullback of quasi-coherent modules along a flat morphism of schemes preserves finite limits. -/
instance preservesFiniteLimits_pullback_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    PreservesFiniteLimits (pullback f) :=
  have : PreservesFiniteLimits (pullback f ⋙ toModules X) :=
    preservesFiniteLimits_of_natIso (pullbackCompιIso f).symm
  preservesFiniteLimits_of_reflects_of_preserves (pullback f) (toModules X)

end TauCeti.AlgebraicGeometry.QuasicoherentSheaf
