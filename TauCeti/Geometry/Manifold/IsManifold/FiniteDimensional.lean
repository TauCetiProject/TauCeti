/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Finite bases of tangent spaces

The cardinality of a finite basis of a tangent space equals the dimension of the model space.
-/

public section

namespace Module.Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A finite basis of a tangent space has as many indices as the dimension of the model space. -/
theorem card_eq_finrank_tangentSpace_model {x : M} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 (TangentSpace I x)) :
    Fintype.card ι = Module.finrank 𝕜 E :=
  (Module.finrank_eq_card_basis b).symm.trans (TauCeti.finrank_tangentSpace x)

end Module.Basis
