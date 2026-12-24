/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Choi
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# The transpose on `M_m(ℂ)` is positive but not `2`-positive

The transpose on complex square matrices `CStarMatrix m m ℂ` is `1`-positive, that is, positive
(`isNPositive_one_transpose`). It is unital, but as soon as `m` has two distinct indices `i ≠ j`
it is not `2`-positive (`not_isNPositive_two_transpose`): it violates the Kadison–Schwarz
inequality `φ(a)⋆ φ(a) ≤ φ(a⋆a)` at the matrix unit `E_ij`. So `1`-positivity does not imply
`2`-positivity, and `TauCeti.IsNPositive.star_map_mul_map_le_of_map_one` cannot assume positivity
in place of `2`-positivity.

Choi's criterion gives a second route. The Choi matrix of the transpose on `M_m(ℂ)` is
`∑ i j, E_ij ⊗ E_ji`, the permutation matrix of the flip `(i, a) ↦ (a, i)`
(`choiMatrix_transposeₗ`). For `i ≠ j` it has the eigenvector `e_(i,j) - e_(j,i)` with
eigenvalue `-1` (`TauCeti.permMatrix_prodComm_mulVec_single_sub_single`), so it is not positive
semidefinite (`not_posSemidef_choiMatrix_transposeₗ`), and by Choi's criterion the transpose is
not `card m`-positive, hence not completely positive (the `example` at the end of the file).

## References

* M.-D. Choi, *Completely positive linear maps on complex matrices*, Linear Algebra and its
  Applications 10 (1975), 285–290.
-/

public section

open scoped ComplexOrder Matrix
open CStarMatrix

namespace TauCeti.CompletelyPositiveMapExample

/-- The transpose on complex square matrices is `1`-positive. -/
theorem isNPositive_one_transpose {m : Type*} [Fintype m] :
    IsNPositive 1 (CStarMatrix.transposeₗ ℂ : CStarMatrix m m ℂ →ₗ[ℂ] _) := by
  refine isNPositive_one_iff.mpr fun M hM =>
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun x => ?_
  -- The quadratic form of the transpose at `x` is that of `M` at `star x`.
  convert CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (star x) using 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- On `M_m(ℂ)`, with `m` having two distinct indices, the transpose is not `2`-positive. -/
theorem not_isNPositive_two_transpose {m : Type*} [Fintype m] [Nontrivial m] :
    ¬ IsNPositive 2 (CStarMatrix.transposeₗ ℂ : CStarMatrix m m ℂ →ₗ[ℂ] _) := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne m
  set T : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix m m ℂ := CStarMatrix.transposeₗ ℂ
  have hT (M : CStarMatrix m m ℂ) (k l : m) : T M k l = M l k := by
    simp [T]
  intro h
  have h1 : T 1 = 1 := by
    ext k l
    simp [hT, CStarMatrix.one_apply, eq_comm]
  -- At `a = E_ij`, the `(i, i)` entry of `T (a⋆a) - (T a)⋆ (T a) = E_jj - E_ii` is `-1`.
  let a : CStarMatrix m m ℂ := CStarMatrix.ofMatrix (Matrix.single i j 1)
  have hle := sub_nonneg.mpr (h.star_map_mul_map_le_of_map_one h1 a)
  have := CStarMatrix.diag_nonneg_of_nonneg hle i
  norm_num [a, hT, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
    Matrix.single_apply, hij.symm] at this

section Choi

/-! ### The Choi matrix of the transpose -/

/-- The transpose of `M_m(ℂ)`, read on ordinary matrices, is `Matrix.transpose`. -/
private theorem ofMatrix_symm_comp_transposeₗ_comp_ofMatrix {m : Type*} :
    ofMatrix.symm ∘ (transposeₗ ℂ : CStarMatrix m m ℂ →ₗ[ℂ] _) ∘ ofMatrix = Matrix.transpose :=
  funext fun X => by
    ext i j
    simp [CStarMatrix.transpose_apply]

/-- The Choi matrix of the transpose on `M_m(ℂ)` is `∑ i j, E_ij ⊗ E_ji`, the permutation matrix of
the flip `(i, a) ↦ (a, i)`. -/
theorem choiMatrix_transposeₗ {m : Type*} [DecidableEq m] :
    choiMatrix (ofMatrix.symm ∘ (transposeₗ ℂ : CStarMatrix m m ℂ →ₗ[ℂ] _) ∘ ofMatrix) =
      Equiv.Perm.permMatrix ℂ (Equiv.prodComm m m) := by
  rw [ofMatrix_symm_comp_transposeₗ_comp_ofMatrix, choiMatrix_transpose]

/-- On `M_m(ℂ)`, with `m` having two distinct indices, the Choi matrix of the transpose is not
positive semidefinite. -/
theorem not_posSemidef_choiMatrix_transposeₗ {m : Type*} [DecidableEq m] [Nontrivial m] :
    ¬ (choiMatrix (ofMatrix.symm ∘ (transposeₗ ℂ : CStarMatrix m m ℂ →ₗ[ℂ] _) ∘
      ofMatrix)).PosSemidef := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne m
  intro h
  -- The principal `2 × 2` block at the indices `(i, j)` and `(j, i)` is the flip of `ℂ²`, whose
  -- quadratic form at `(1, -1)` is `-2`.
  have hsub : (Equiv.Perm.permMatrix ℂ (Equiv.prodComm m m)).submatrix ![(i, j), (j, i)]
      ![(i, j), (j, i)] = !![0, 1; 1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [PEquiv.toMatrix_apply, hij, hij.symm]
  have := (h.submatrix ![(i, j), (j, i)]).dotProduct_mulVec_nonneg ![1, -1]
  rw [choiMatrix_transposeₗ, hsub] at this
  norm_num [dotProduct, Fin.sum_univ_two, Complex.le_def] at this

/- The transpose is not completely positive, by Choi's criterion: on `M_m(ℂ)`, with `m` having two
distinct indices, it is not `card m`-positive, since its Choi matrix is not positive semidefinite.
This also follows from `not_isNPositive_two_transpose` by `IsNPositive.mono`. -/
example {m : Type*} [Fintype m] [Nontrivial m] :
    ¬ IsNPositive (Fintype.card m) (transposeₗ ℂ : CStarMatrix m m ℂ →ₗ[ℂ] _) := by
  classical
  exact fun h =>
    not_posSemidef_choiMatrix_transposeₗ (isNPositive_card_iff_posSemidef_choiMatrix.mp h)

end Choi

end TauCeti.CompletelyPositiveMapExample
