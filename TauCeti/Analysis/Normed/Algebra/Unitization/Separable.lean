/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Unitization

/-!
# Separability of the unitization

The unitization `Unitization 𝕜 A` of a normed algebra carries the product topology of `𝕜 × A`
(`Unitization.uniformEquivProd`), so it is separable when `𝕜` and `A` are.
-/

public section

open TopologicalSpace

namespace Unitization

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [SeparableSpace 𝕜] [SeparableSpace A]

/-- The unitization of a separable normed algebra over a separable field is separable. -/
instance instSeparableSpace : SeparableSpace (Unitization 𝕜 A) :=
  (uniformEquivProd (𝕜 := 𝕜) (A := A)).symm.surjective.denseRange.separableSpace
    (uniformEquivProd (𝕜 := 𝕜) (A := A)).symm.uniformContinuous.continuous

end Unitization
