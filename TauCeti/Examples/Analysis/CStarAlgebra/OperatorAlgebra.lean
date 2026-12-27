/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.OperatorAlgebra
public import TauCeti.Analysis.Complex.HolomorphicFunctions.DiscAlgebra.Boundary
import TauCeti.Algebra.Star.NonUnitalSubalgebra.SelfAdjoint
import TauCeti.Analysis.CStarAlgebra.Representation.GNS

/-!
# The disc algebra as an operator algebra

The disc algebra `A(𝔻)` is a closed subalgebra of the C⋆-algebra `C(𝕋)` of continuous functions on
the unit circle, so it is an operator algebra in every faithful representation of `C(𝕋)`
(`discOperatorAlgebra`). It is not self-adjoint: the operator algebra of its adjoints is different
(`star_discOperatorAlgebra_ne`).
-/

public section

open Metric

namespace TauCeti.OperatorAlgebraExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : C(sphere (0 : ℂ) 1, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)

/-- The disc algebra as an operator algebra, in a faithful representation `π` of `C(𝕋)`. -/
noncomputable def discOperatorAlgebra : OperatorAlgebra H :=
  .ofFaithful π hπ (boundaryDiscAlgebra 0 1).toNonUnitalSubalgebra
    (isClosed_boundaryDiscAlgebra 0 1)

/-- The operator algebra of the disc algebra is not self-adjoint. -/
theorem star_discOperatorAlgebra_ne : star (discOperatorAlgebra π hπ) ≠ discOperatorAlgebra π hπ :=
  fun h ↦ not_isSelfAdjoint_boundaryDiscAlgebra (c := 0) one_pos <|
    Subalgebra.isSelfAdjoint_toNonUnitalSubalgebra_iff.1 <|
      OperatorAlgebra.isSelfAdjoint_ofFaithful_iff.1 (isSelfAdjoint_iff.2 h)

/-- There is a Hilbert space with an operator algebra that is not self-adjoint. -/
theorem exists_operatorAlgebra_star_ne :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : OperatorAlgebra H), star S ≠ S := by
  obtain ⟨H, _, _, _, π, hπ, -⟩ :=
    CStarAlgebra.exists_faithful_nondegenerate_representation C(sphere (0 : ℂ) 1, ℂ)
  exact ⟨H, _, _, _, discOperatorAlgebra π hπ, star_discOperatorAlgebra_ne π hπ⟩

end TauCeti.OperatorAlgebraExample
