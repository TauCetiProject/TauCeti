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
positive element, so its standard module `H_{K(H)}` is not countably generated. This is why the
converse half of the characterization of countably generated modules as complemented submodules of
`H_A` (`CStarModule.isCountablyGenerated_iff_exists_adjoint_comp_self_eq_id_standardModule`) assumes
`A` to be σ-unital: `H_{K(H)}` is a complemented submodule of itself.

The algebra `K(H)` is realized as the module-compact operators
`TauCeti.AdjointableMap.compactOperatorIdeal ℂ H` of the Hilbert `ℂ`-module `H`. A strictly
positive element of it would make `H` countably generated over `ℂ`, that is, separable.
-/

public section

open TauCeti TauCeti.AdjointableMap
open scoped ComplexOrder WithCStarModule

namespace TauCeti.StabilizationExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Hilbert space that is countably generated as a Hilbert `ℂ`-module is separable. -/
theorem separableSpace_of_isCountablyGenerated (h : CStarModule.IsCountablyGenerated ℂ H) :
    TopologicalSpace.SeparableSpace H := by
  obtain ⟨s, hs, hd⟩ := CStarModule.isCountablyGenerated_iff.mp h
  refine TopologicalSpace.isSeparable_univ_iff.mp ((hs.isSeparable.span (R := ℂ)).closure.mono ?_)
  rw [← hd.closure_eq]
  refine closure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, x, hx, rfl⟩
  exact Submodule.smul_mem _ a (Submodule.subset_span hx)

/-- For a nonseparable Hilbert space `H`, the algebra `K(H)` of compact operators is not σ-unital:
it has no strictly positive element. -/
theorem not_exists_isStrictlyPositive_compactOperatorIdeal [CompleteSpace H]
    (hH : ¬ TopologicalSpace.SeparableSpace H) :
    ¬ ∃ k : compactOperatorIdeal ℂ H, CStarAlgebra.IsStrictlyPositive k := fun h ↦
  hH <| separableSpace_of_isCountablyGenerated <|
    CStarModule.isCountablyGenerated_of_exists_isStrictlyPositive h

/-- For a nonseparable Hilbert space `H`, the standard module of `K(H)` is not countably
generated. -/
theorem not_isCountablyGenerated_standardModule [CompleteSpace H]
    (hH : ¬ TopologicalSpace.SeparableSpace H) :
    ¬ CStarModule.IsCountablyGenerated (compactOperatorIdeal ℂ H)ᵐᵒᵖ
      (standardModule (compactOperatorIdeal ℂ H)) := fun h ↦
  not_exists_isStrictlyPositive_compactOperatorIdeal hH
    (standardModule.isCountablyGenerated_iff.mp h)

end TauCeti.StabilizationExample
