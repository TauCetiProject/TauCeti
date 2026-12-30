/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
public import TauCeti.QuantumGroups.FreeOrthogonal.Hopf

/-!
# The fundamental right comodule of the free orthogonal quantum group

The fundamental matrix defines a right coaction on column vectors over the coordinate
bialgebra for every parameter matrix. In the coordinate basis its coefficients are the
fundamental generators.
-/

public section

namespace TauCeti.FreeOrthogonalAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] (F : Matrix n n ℂ)

/-- The fundamental right comodule on column vectors. Its matrix in the coordinate basis
is computed by `coefficientMatrix_fundamentalComodule`. -/
@[instance_reducible]
noncomputable def fundamentalComodule : Comodule ℂ (FreeOrthogonalAlgebra F) (n → ℂ) :=
  Comodule.matrixComodule ℂ (fundamentalMatrix F) (map_comulAlgHom_fundamentalMatrix F)
    (Comodule.counit_basisFun_of_map_counit ℂ _ (map_counitAlgHom_fundamentalMatrix F))

/-- In the coordinate basis, the coefficient matrix of the fundamental comodule is the
fundamental matrix. -/
theorem coefficientMatrix_fundamentalComodule :
    letI := fundamentalComodule F
    Comodule.coefficientMatrix (C := FreeOrthogonalAlgebra F) (Pi.basisFun ℂ n) =
      fundamentalMatrix F := by
  unfold fundamentalComodule
  exact Comodule.coefficientMatrix_matrixComodule _ _ _ _

end TauCeti.FreeOrthogonalAlgebra
