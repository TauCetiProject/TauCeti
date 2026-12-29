/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.CompactType
public import TauCeti.QuantumGroups.FreeOrthogonal.FundamentalComodule
public import TauCeti.QuantumGroups.FreeOrthogonal.Star
import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Coefficients

/-!
# Compact type of the free orthogonal Hopf star algebra

The entries of the fundamental matrix generate the entire algebra: the conjugate matrix
is a scalar-matrix conjugate of the fundamental one. Its unitary coefficients therefore
span the core under tensor products, and the core has a positive Haar functional.

The argument uses Neshveyev and Tuset, *Compact Quantum Groups and Their Representation
Categories*, Theorem 1.6.6, through the existing compact-type criterion, as in
`TauCeti.OqSL2.span_unitaryCoefficientSet_eq_top`.
-/

public section

namespace TauCeti.FreeOrthogonalAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] (F : Matrix n n ℂ)

variable [Invertible F]

variable [Fact (F * F.map star ∈ Set.range (Matrix.scalar n))]

/-- In the coordinate basis, the fundamental comodule has a unitary coefficient matrix. -/
theorem coefficientMatrix_fundamentalComodule_mem_unitary :
    letI := fundamentalComodule F
    Comodule.coefficientMatrix (C := FreeOrthogonalAlgebra F) (Pi.basisFun ℂ n) ∈ unitary _ := by
  rw [coefficientMatrix_fundamentalComodule F]
  exact fundamentalMatrix_mem_unitary

/-- Finite unitary comodule coefficients linearly span the core. -/
theorem span_unitaryCoefficientSet_eq_top :
    Submodule.span ℂ (unitaryCoefficientSet (FreeOrthogonalAlgebra F)) = ⊤ := by
  apply span_unitaryCoefficientSet_eq_top_of_adjoin_eq_top _ (adjoin_range_fundamentalMatrix F)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let := fundamentalComodule F
  have h := (Pi.basisFun ℂ n).coefficientMatrix_mem_unitaryCoefficientSet
    (coefficientMatrix_fundamentalComodule_mem_unitary F) i j
  rwa [coefficientMatrix_fundamentalComodule F] at h

/-- The free orthogonal Hopf star algebra admits a normalized positive Haar functional. -/
theorem nonempty_algebraicHaar : Nonempty (AlgebraicHaar (FreeOrthogonalAlgebra F)) :=
  compactType_iff.mpr (span_unitaryCoefficientSet_eq_top F)

end TauCeti.FreeOrthogonalAlgebra
