/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Manifold derivatives on a product of normed spaces

A product `E × E'` of normed spaces is a manifold in two ways: modelled on itself, by
`𝓘(𝕜, E × E')`, and as the product of the manifolds `E` and `E'`, by `𝓘(𝕜, E).prod 𝓘(𝕜, E')`.
Mathlib's `mfderiv_eq_fderiv` identifies the manifold derivative with the derivative for the first
model. This file does the same for the second.

## Main results

* `TauCeti.mfderiv_modelProd_eq_fderiv`: for the product model, the manifold derivative of a map
  `E × E' → F` is its derivative.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For the product model on `E × E'`, the manifold derivative of a map to a normed space is its
derivative. No differentiability is assumed: otherwise both sides are `0`. -/
theorem mfderiv_modelProd_eq_fderiv (f : E × E' → F) (q : E × E') :
    mfderiv (𝓘(𝕜, E).prod 𝓘(𝕜, E')) 𝓘(𝕜, F) f q = fderiv 𝕜 f q := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

end TauCeti
