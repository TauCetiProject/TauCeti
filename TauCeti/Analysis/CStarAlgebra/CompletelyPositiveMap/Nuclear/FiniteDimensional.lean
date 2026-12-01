/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.CompletelyPositive
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Matrix
import TauCeti.Analysis.CStarAlgebra.GNS.FiniteDimensional

/-!
# Finite-dimensional unital C⋆-algebras are nuclear

A finite-dimensional unital C⋆-algebra `A` embeds unitally in some matrix algebra `M_d(ℂ)`
(`TauCeti.CStarAlgebra.exists_injective_starAlgHom_cstarMatrix`). The trace-orthogonal
conditional expectation `M_d(ℂ) → A` of `StarAlgHom.cstarMatrixConditionalExpectation` is a
completely positive contraction retracting this embedding, so the identity of `A` factors exactly
through one matrix algebra and `A` is nuclear
(`TauCeti.CStarAlgebra.IsNuclear.of_finiteDimensional`). Nuclearity of finite-dimensional
C⋆-algebras given without a unit is not proved here.
-/

public section

open scoped ComplexOrder

namespace TauCeti.CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

/-- **Finite-dimensional unital C⋆-algebras are nuclear.** -/
instance IsNuclear.of_finiteDimensional [PartialOrder A] [StarOrderedRing A] : IsNuclear A := by
  obtain ⟨d, π, hπ⟩ := exists_injective_starAlgHom_cstarMatrix (A := A)
  let E := π.cstarMatrixConditionalExpectation hπ
  exact .of_retract (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π)
    (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap E)
    (NonUnitalStarAlgHom.norm_apply_le π) E.norm_map_le E.map_inclusion

end TauCeti.CStarAlgebra
