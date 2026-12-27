/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.CompactType
public import TauCeti.QuantumGroups.OqSL2.FundamentalComodule
public import TauCeti.QuantumGroups.OqSL2.Star
import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Coefficients

/-!
# Compact type of the SU_q(2) coordinate algebra

The fundamental unitary coefficients generate the coordinate algebra. Tensor products then
give linear spanning by finite unitary coefficients, so the algebraic core admits a normalized
positive Haar functional.

## References

* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Theorem 1.6.6, for compact type from generation by unitary coefficients.
-/

public section

namespace TauCeti.OqSL2

variable (q : ℂ) [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]

/-- In column coordinates the fundamental comodule has a unitary coefficient matrix. -/
theorem coefficientMatrix_fundamentalComodule_mem_unitary :
    letI := fundamentalComodule q
    Comodule.coefficientMatrix (C := OqSL2 q) (Pi.basisFun ℂ (Fin 2)) ∈ unitary _ := by
  rw [coefficientMatrix_fundamentalComodule q]
  exact fundamentalMatrix_mem_unitary q

/-- The algebraic core of SU_q(2) is spanned by its finite unitary coefficients. -/
theorem span_unitaryCoefficientSet_eq_top :
    Submodule.span ℂ (unitaryCoefficientSet (OqSL2 q)) = ⊤ := by
  apply span_unitaryCoefficientSet_eq_top_of_adjoin_eq_top _ (adjoin_range_generator q)
  rintro _ ⟨g, rfl⟩
  let _ := fundamentalComodule q
  let b := Pi.basisFun ℂ (Fin 2)
  have h := b.coefficientMatrix_mem_unitaryCoefficientSet
    (coefficientMatrix_fundamentalComodule_mem_unitary q) g.row g.col
  dsimp only [b] at h
  rwa [coefficientMatrix_fundamentalComodule q, fundamentalMatrix_row_col] at h

/-- The algebraic core of SU_q(2) admits a normalized positive Haar functional. -/
theorem nonempty_algebraicHaar : Nonempty (AlgebraicHaar (OqSL2 q)) :=
  compactType_iff.mpr (span_unitaryCoefficientSet_eq_top q)

end TauCeti.OqSL2
