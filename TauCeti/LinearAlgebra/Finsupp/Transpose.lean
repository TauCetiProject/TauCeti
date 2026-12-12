/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Maps between free modules with transposed matrix coefficients

For finite index types `ι` and `κ` and coefficients `f : ι → κ → R`, the `R`-linear map
`Finsupp.linearCombination R (fun i => Finsupp.equivFunOnFinite.symm (f i))` from `ι →₀ R` to
`κ →₀ R` sends the basis vector `i` to `∑ j, f i j • j`. Its matrix in the standard bases is the
transpose of `Matrix.of f` (`Finsupp.toMatrix_linearCombination_equivFunOnFinite_symm`).

This file compares such a map with the map whose coefficients are transposed, possibly after
relabelling the index types along equivalences: a map with coefficients `g : κ' → ι' → R` such
that `g j i = f (eι i) (eκ j)`. Chain complexes of this shape arise when the generators are kept
and every count from `x` to `y` is read as a count from `y` to `x`, as for the Heegaard Floer
complex of a three-manifold with the reversed orientation. Over a commutative semiring the two
maps square to zero together, and over a field their ranges have the same dimension, since a
matrix and its transpose have the same rank (`LinearMap.finrank_range_eq_of_toMatrix_eq_transpose`).

## Main results

* `Finsupp.toMatrix_linearCombination_equivFunOnFinite_symm`: the matrix of the map with matrix
  coefficients `f` in the standard bases is the transpose of `Matrix.of f`.
* `Finsupp.finrank_range_linearCombination_equivFunOnFinite_symm_eq_of_transpose`: the maps with
  transposed coefficients have ranges of the same dimension.
* `Finsupp.linearCombination_equivFunOnFinite_symm_comp_self_eq_zero_iff_of_transpose`: the
  maps with transposed coefficients square to zero together.
-/

public section

open Module
open scoped Matrix

namespace Finsupp

section CommSemiring

variable {ι κ ι' R : Type*} [CommSemiring R]

/-- The matrix, in the standard bases, of the `R`-linear map on free modules with matrix
coefficients `f`, sending the basis vector `i` to `∑ j, f i j • j`, is the transpose of
`Matrix.of f`. -/
@[simp]
theorem toMatrix_linearCombination_equivFunOnFinite_symm [Fintype ι] [DecidableEq ι] [Finite κ]
    (f : ι → κ → R) :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        (Finsupp.linearCombination R fun i => Finsupp.equivFunOnFinite.symm (f i)) =
      (Matrix.of f)ᵀ := by
  ext j i
  simp [LinearMap.toMatrix_apply]

/-- **Transposed coefficients and squares.** Let `g j i = f (e i) (e j)` for an equivalence
`e : ι' ≃ ι`. Then the map with matrix coefficients `g` squares to zero exactly when the map with
matrix coefficients `f` does. The matrix of the first, in the standard basis relabelled along
`e`, is `Matrix.of f`, and the matrix of the second, in the standard basis, is its transpose. -/
theorem linearCombination_equivFunOnFinite_symm_comp_self_eq_zero_iff_of_transpose [Finite ι]
    [Finite ι'] {f : ι → ι → R} {g : ι' → ι' → R} (e : ι' ≃ ι)
    (h : ∀ i j, g j i = f (e i) (e j)) :
    Finsupp.linearCombination R (fun i => Finsupp.equivFunOnFinite.symm (g i)) ∘ₗ
        Finsupp.linearCombination R (fun i => Finsupp.equivFunOnFinite.symm (g i)) = 0 ↔
      Finsupp.linearCombination R (fun i => Finsupp.equivFunOnFinite.symm (f i)) ∘ₗ
        Finsupp.linearCombination R (fun i => Finsupp.equivFunOnFinite.symm (f i)) = 0 := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  let b := (Finsupp.basisSingleOne : Basis ι' R (ι' →₀ R)).reindex e
  have hg : LinearMap.toMatrix b b
      (Finsupp.linearCombination R fun i => Finsupp.equivFunOnFinite.symm (g i)) = Matrix.of f := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, h]
  let b₀ : Basis ι R (ι →₀ R) := Finsupp.basisSingleOne
  rw [← (LinearMap.toMatrix b b).map_eq_zero_iff, LinearMap.toMatrix_comp b b b, hg,
    ← (LinearMap.toMatrix b₀ b₀).map_eq_zero_iff, LinearMap.toMatrix_comp b₀ b₀ b₀,
    toMatrix_linearCombination_equivFunOnFinite_symm, ← Matrix.transpose_mul,
    Matrix.transpose_eq_zero]

end CommSemiring

section Field

variable {ι κ ι' κ' K : Type*} [Field K]

/-- **Transposed coefficients and ranks.** Let `g j i = f (eι i) (eκ j)` for equivalences
`eι : ι' ≃ ι` and `eκ : κ' ≃ κ` of finite types. Then the maps with matrix coefficients `f` and `g`
have ranges of the same dimension: in the standard bases, relabelled along `eι` and `eκ` for the
second, their matrices are transposes of each other. -/
theorem finrank_range_linearCombination_equivFunOnFinite_symm_eq_of_transpose [Finite κ]
    [Finite ι'] {f : ι → κ → K} {g : κ' → ι' → K} (eι : ι' ≃ ι)
    (eκ : κ' ≃ κ) (h : ∀ i j, g j i = f (eι i) (eκ j)) :
    finrank K (LinearMap.range
        (Finsupp.linearCombination K fun j => Finsupp.equivFunOnFinite.symm (g j))) =
      finrank K (LinearMap.range
        (Finsupp.linearCombination K fun i => Finsupp.equivFunOnFinite.symm (f i))) := by
  classical
  have := Finite.of_equiv ι' eι
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine LinearMap.finrank_range_eq_of_toMatrix_eq_transpose (c := Finsupp.basisSingleOne)
    (c' := Finsupp.basisSingleOne) (e := Finsupp.basisSingleOne.reindex eι)
    (e' := Finsupp.basisSingleOne.reindex eκ) ?_
  ext i j
  simp [LinearMap.toMatrix_apply, h]

end Field

end Finsupp
