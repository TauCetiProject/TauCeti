/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Reconstructing a rational Specht vector from its standard tabloid coefficients

The recovery map takes an ambient tabloid vector. On a vector in the Specht submodule, its
coordinates reconstruct the vector in the standard polytabloid basis.
-/

open scoped BigOperators

namespace TauCeti.Examples

/-- Reading a Specht vector in the permutation module and expanding it gives the original vector. -/
example (μ : YoungDiagram) (v : (spechtSubrepresentation (R := ℚ) μ).toSubmodule) :
    ∑ T, standardPolytabloidCoords ℚ μ v T • standardPolytabloidBasis μ T = v := by
  simp

end TauCeti.Examples
