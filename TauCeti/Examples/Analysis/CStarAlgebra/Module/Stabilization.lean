/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Stabilization

/-!
# A standard module that is not countably generated

For a nonseparable Hilbert space `H`, the C⋆-algebra `K(H)` of compact operators has no strictly
positive element, by
`TauCeti.AdjointableMap.not_exists_isStrictlyPositive_compactOperatorIdeal_of_not_separableSpace`;
so its standard module `H_{K(H)}` is not countably generated. This is why the converse half of the
characterization of countably generated modules by adjointable isometries into `H_A`
(`CStarModule.isCountablyGenerated_iff_exists_adjoint_comp_self_eq_id_standardModule`) assumes `A`
to be σ-unital: `H_{K(H)}` is a complemented submodule of itself.

The algebra `K(H)` is realized as the module-compact operators
`TauCeti.AdjointableMap.compactOperatorIdeal ℂ H` of the Hilbert `ℂ`-module `H`.
-/

public section

open TauCeti TauCeti.AdjointableMap
open scoped ComplexOrder WithCStarModule

namespace TauCeti.StabilizationExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a nonseparable Hilbert space `H`, the standard module of `K(H)` is not countably
generated. -/
theorem not_isCountablyGenerated_standardModule [CompleteSpace H]
    (hH : ¬ TopologicalSpace.SeparableSpace H) :
    ¬ CStarModule.IsCountablyGenerated (compactOperatorIdeal ℂ H)ᵐᵒᵖ
      (standardModule (compactOperatorIdeal ℂ H)) := fun h ↦
  not_exists_isStrictlyPositive_compactOperatorIdeal_of_not_separableSpace hH
    (standardModule.isCountablyGenerated_iff.mp h)

end TauCeti.StabilizationExample
