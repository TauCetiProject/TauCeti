/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.AdaptedBasis.OfExchangeMatrix

/-!
# Lattice bases of small exchange matrices

For the skew-symmetrizable matrix `!![0, 1; -2, 0]` with symmetrizer `(2, 1)`, the lattice
basis has weights `(1, 2)`, and its lattice matrix is the transpose. For the `1 × 1` zero
matrix with symmetrizer `2`, the lattice basis has weight one, so the symmetrizer read off from it
is `1`: the chosen symmetrizer is not recovered.
-/

public section

noncomputable section

namespace TauCeti.Examples

open Matrix

/-- The exchange matrix with rows `(0, 1)` and `(-2, 0)` and symmetrizer `(2, 1)`. -/
def typeBTwoExchangeMatrix : ExchangeMatrix (Function.Embedding.refl (Fin 2)) where
  matrix := !![0, 1; -2, 0]
  symmetrizer := ![2, 1]
  isSkewSymmetrizer := ⟨by decide, by decide⟩

/-- The lattice weights of the symmetrizer `(2, 1)` are `(1, 2)`. -/
theorem typeBTwoExchangeMatrix_fzToLatticeWeight :
    typeBTwoExchangeMatrix.fzToLatticeWeight = ![1, 2] := by
  have hL : typeBTwoExchangeMatrix.symmetrizerLcm = 2 := by
    rw [ExchangeMatrix.symmetrizerLcm_eq_lcm_univ, typeBTwoExchangeMatrix]
    decide
  funext i
  refine (typeBTwoExchangeMatrix.fzToLatticeWeight_row i).trans ?_
  rw [hL, typeBTwoExchangeMatrix]
  fin_cases i <;> rfl

/-- The lattice matrix is the transpose of the exchange matrix. -/
theorem typeBTwoExchangeMatrix_exchangeMatrix_fzToLattice :
    typeBTwoExchangeMatrix.fzToLattice.exchangeMatrix = !![0, -2; 1, 0] := by
  ext i j
  refine (typeBTwoExchangeMatrix.exchangeMatrix_fzToLattice_row i j).trans ?_
  rw [typeBTwoExchangeMatrix]
  fin_cases i <;> fin_cases j <;> simp

/-- The `1 × 1` zero exchange matrix with the nonprimitive symmetrizer `2`. -/
def zeroExchangeMatrix : ExchangeMatrix (Function.Embedding.refl Unit) where
  matrix := 0
  symmetrizer _ := 2
  isSkewSymmetrizer := ⟨by decide, by decide⟩

/-- The symmetrizer `2` of the `1 × 1` zero matrix is replaced by `1`. -/
theorem zeroExchangeMatrix_latticeToFZ_symmetrizer :
    zeroExchangeMatrix.fzToLattice.latticeToFZ.symmetrizer
      (zeroExchangeMatrix.unfrozenIndexEquiv ()) = 1 := by
  rw [ExchangeMatrix.latticeToFZ_fzToLattice_symmetrizer, zeroExchangeMatrix]
  decide

end TauCeti.Examples
