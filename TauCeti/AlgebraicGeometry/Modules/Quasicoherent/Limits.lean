/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic

import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Finite limits of quasi-coherent modules

Quasi-coherent modules on a scheme are closed under finite limits in all modules, so their category
has finite limits and the inclusion into all modules preserves them.

## Main declarations

* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.hasFiniteLimits`: the category of quasi-coherent
  modules on a scheme has finite limits.
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesFiniteLimits_toModules`: the inclusion into
  all modules preserves finite limits.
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

end TauCeti.AlgebraicGeometry.QuasicoherentSheaf
