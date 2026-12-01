/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear.Unitization
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.CompletelyPositive
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Matrix
import TauCeti.Analysis.CStarAlgebra.GNS.FiniteDimensional

/-!
# Finite-dimensional C⋆-algebras are nuclear

A finite-dimensional unital C⋆-algebra `A` embeds unitally in some matrix algebra `M_d(ℂ)`
(`TauCeti.CStarAlgebra.exists_injective_starAlgHom_cstarMatrix`). The trace-orthogonal
conditional expectation `M_d(ℂ) → A` of `StarAlgHom.cstarMatrixConditionalExpectation` is a
completely positive contraction retracting this embedding, so the identity of `A` factors exactly
through one matrix algebra and `A` is nuclear. A finite-dimensional C⋆-algebra given without a
unit has a finite-dimensional unitization, which is therefore nuclear, and nuclearity passes from
the unitization back to the algebra (`TauCeti.CStarAlgebra.IsNuclear.of_unitization`), so every
finite-dimensional C⋆-algebra is nuclear (`TauCeti.CStarAlgebra.IsNuclear.of_finiteDimensional`).
-/

public section

open scoped ComplexOrder

namespace TauCeti.CStarAlgebra

/-- Finite-dimensional unital C⋆-algebras are nuclear: the identity factors through the
conditional expectation onto the range of a unital embedding in a matrix algebra. -/
private theorem isNuclear_of_finiteDimensional_of_unital {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [PartialOrder A] [StarOrderedRing A] : IsNuclear A := by
  obtain ⟨d, π, hπ⟩ := exists_injective_starAlgHom_cstarMatrix (A := A)
  let E := π.cstarMatrixConditionalExpectation hπ
  exact .of_retract (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π)
    (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap E)
    (NonUnitalStarAlgHom.norm_apply_le π) E.norm_map_le E.map_inclusion

/-- **Finite-dimensional C⋆-algebras are nuclear**, with or without a unit: the unitization is
finite-dimensional and unital, hence nuclear, and nuclearity passes to `A`. -/
instance IsNuclear.of_finiteDimensional {A : Type*} [NonUnitalCStarAlgebra A]
    [FiniteDimensional ℂ A] [PartialOrder A] [StarOrderedRing A] : IsNuclear A := by
  have : FiniteDimensional ℂ (Unitization ℂ A) :=
    (Unitization.linearEquiv ℂ ℂ A).symm.finiteDimensional
  have : IsNuclear (Unitization ℂ A) := isNuclear_of_finiteDimensional_of_unital
  exact .of_unitization

end TauCeti.CStarAlgebra
