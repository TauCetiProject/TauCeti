/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.Matrix
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# The matrix levels of an operator space

For an operator space `E` and finite index types `m` and `n`, the space `M_{m,n}(E)` of matrices
is itself an operator space: its norm is the matrix norm of `E`, and the norm of a matrix of
matrices is the norm of the flattened matrix, `M_{k,l}(M_{m,n}(E)) = M_{k × m, l × n}(E)`.

As for the other norms on `Matrix m n E`, these structures are not global instances. The norm
induces the entrywise topology, uniformity and bornology of `Matrix m n E`, and the normed group is
defined so that this holds definitionally.

## Main declarations

* `TauCeti.OperatorSpace.matrixNormedAddCommGroup`, `TauCeti.OperatorSpace.matrixNormedSpace`,
  `TauCeti.OperatorSpace.norm_matrixNormedAddCommGroup`: the normed space `M_{m,n}(E)`.
* `TauCeti.OperatorSpace.uniformContinuous_matrixNorm`,
  `TauCeti.OperatorSpace.continuous_matrixNorm`: the matrix norms are uniformly continuous for the
  entrywise uniformity, and so continuous for the entrywise topology.
* `TauCeti.OperatorSpace.matrixOperatorSpace`, `TauCeti.OperatorSpace.matrixNorm_matrix`: the
  operator space `M_{m,n}(E)`.

## References

* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000, Chapter 2.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003, Chapter 2.
-/

public section

open Matrix CStarMatrix Bornology Uniformity
open scoped ComplexOrder Kronecker

namespace TauCeti

namespace OperatorSpace

variable {m n : Type*} [Fintype m] [Fintype n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace E]

variable (m n E) in
/-- The matrix norm of an operator space, as a norm on `Matrix m n E`. -/
noncomputable abbrev matrixNormInst : Norm (Matrix m n E) := ⟨matrixNorm⟩

variable (m n E) in
/-- The matrix norms of an operator space satisfy the axioms of a normed space. -/
theorem matrixNormedSpaceCore : letI := matrixNormInst m n E; NormedSpace.Core ℂ (Matrix m n E) :=
  letI := matrixNormInst m n E
  -- By definition of `matrixNormInst`, the norm of `x : Matrix m n E` is `matrixNorm x`.
  { norm_nonneg := matrixNorm_nonneg
    norm_smul := matrixNorm_smul
    norm_triangle := matrixNorm_add_le
    norm_eq_zero_iff := fun _ ↦ matrixNorm_eq_zero_iff }

section Topology

variable (m n E) in
/-- A copy of `Matrix m n E`, whose normed group is `NormedAddCommGroup.ofCore` for the core
`matrixNormedSpaceCore m n E`. Its topology is not definitionally the entrywise one. -/
private def Level : Type _ := Matrix m n E

private noncomputable instance instNormedAddCommGroupLevel : NormedAddCommGroup (Level m n E) :=
  letI := matrixNormInst m n E
  NormedAddCommGroup.ofCore (E := Matrix m n E) (matrixNormedSpaceCore m n E)

private theorem norm_level (x : Level m n E) : ‖x‖ = matrixNorm (E := E) x := rfl

private def Level.toMatrix : Level m n E →+ Matrix m n E := AddMonoidHom.id (Matrix m n E)

open scoped Matrix.Norms.Elementwise

private theorem lipschitzWith_toMatrix : LipschitzWith 1 (Level.toMatrix : Level m n E → _) :=
  AddMonoidHomClass.lipschitz_of_bound_nnNorm _ _ fun x ↦ by
    rw [one_mul, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Matrix.norm_le_iff (norm_nonneg _)]
    exact fun i j ↦ (norm_entry_le_matrixNorm (E := E) x i j).trans_eq (norm_level x).symm

private theorem antilipschitzWith_toMatrix :
    AntilipschitzWith (Fintype.card m * Fintype.card n) (Level.toMatrix : Level m n E → _) :=
  AddMonoidHomClass.antilipschitz_of_bound _ fun x ↦ by
    calc ‖x‖ ≤ ∑ i, ∑ j, ‖Level.toMatrix x i j‖ :=
          (norm_level x).trans_le (matrixNorm_le_sum_norm_entry (E := E) x)
      _ ≤ ∑ _ : m, ∑ _ : n, ‖Level.toMatrix x‖ := by
        gcongr with i _ j _
        exact Matrix.norm_apply_le_norm _
      _ = _ := by simp [mul_assoc]

private theorem uniformity_level_eq :
    𝓤 (Level m n E) = (𝓤 (Matrix m n E) : Filter (Matrix m n E × Matrix m n E)) := by
  have h := (antilipschitzWith_toMatrix.isUniformInducing
    (lipschitzWith_toMatrix (m := m) (n := n) (E := E)).uniformContinuous).comap_uniformity
  exact h.symm.trans Filter.comap_id

private theorem cobounded_level_eq :
    cobounded (Level m n E) = (cobounded (Matrix m n E) : Filter (Matrix m n E)) :=
  le_antisymm (antilipschitzWith_toMatrix.tendsto_cobounded.le_comap.trans_eq Filter.comap_id)
    (Filter.comap_id.ge.trans
      (lipschitzWith_toMatrix (m := m) (n := n) (E := E)).comap_cobounded_le)

end Topology

variable (m n E) in
/-- The normed group `M_{m,n}(E)` of matrices over an operator space `E`. Its uniformity and
bornology are the entrywise ones. -/
noncomputable abbrev matrixNormedAddCommGroup : NormedAddCommGroup (Matrix m n E) :=
  letI := matrixNormInst m n E
  letI : Bornology (Matrix m n E) := inferInstanceAs (Bornology (m → n → E))
  -- `ofCoreReplaceAll` compares the entrywise uniformity and bornology with those defined by the
  -- core. The latter are by definition those of `Level m n E`, whose normed group is `ofCore` of
  -- the same core, so the comparison is `uniformity_level_eq` and `cobounded_level_eq`.
  .ofCoreReplaceAll (matrixNormedSpaceCore m n E) (by exact uniformity_level_eq.symm)
    (by
      intro s
      rw [isBounded_def, isBounded_def]
      exact Filter.ext_iff.1 cobounded_level_eq.symm sᶜ)

variable (m n E) in
/-- The normed space `M_{m,n}(E)` of matrices over an operator space `E`. -/
noncomputable abbrev matrixNormedSpace :
    letI := matrixNormedAddCommGroup m n E; NormedSpace ℂ (Matrix m n E) :=
  letI := matrixNormInst m n E
  letI := matrixNormedAddCommGroup m n E
  .ofCore (matrixNormedSpaceCore m n E)

/-- The norm of the normed group `M_{m,n}(E)` is the matrix norm of `E`. -/
theorem norm_matrixNormedAddCommGroup (x : Matrix m n E) :
    letI := matrixNormedAddCommGroup m n E; ‖x‖ = matrixNorm x :=
  (rfl)

/-- The matrix norms of an operator space are uniformly continuous for the entrywise uniformity. -/
theorem uniformContinuous_matrixNorm : UniformContinuous (matrixNorm : Matrix m n E → ℝ) := by
  let := matrixNormedAddCommGroup m n E
  rw [← funext norm_matrixNormedAddCommGroup]
  exact uniformContinuous_norm

/-- The matrix norms of an operator space are continuous functions of the entries. -/
theorem continuous_matrixNorm : Continuous (matrixNorm : Matrix m n E → ℝ) :=
  uniformContinuous_matrixNorm.continuous

section Amplification

private theorem matrixNorm_comp_one_one (x : Matrix (Fin 1) (Fin 1) (Matrix m n E)) :
    matrixNorm (Matrix.comp (Fin 1) (Fin 1) m n E x) = matrixNorm (x 0 0) := by
  have h : Matrix.comp (Fin 1) (Fin 1) m n E x =
      (x 0 0).submatrix (Equiv.uniqueProd m (Fin 1)) (Equiv.uniqueProd n (Fin 1)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [h, matrixNorm_submatrix_equiv]

private theorem matrixNorm_comp_fromBlocks_zero₁₂_zero₂₁ {k l k' l' : ℕ}
    (x : Matrix (Fin k) (Fin l) (Matrix m n E)) (y : Matrix (Fin k') (Fin l') (Matrix m n E)) :
    matrixNorm (Matrix.comp _ _ m n E
      ((fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) =
      max (matrixNorm (Matrix.comp _ _ m n E x)) (matrixNorm (Matrix.comp _ _ m n E y)) := by
  have h : Matrix.comp _ _ m n E
      ((fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      (fromBlocks (Matrix.comp _ _ m n E x) 0 0 (Matrix.comp _ _ m n E y)).submatrix
        ((finSumFinEquiv.symm.prodCongr (.refl m)).trans (.sumProdDistrib _ _ _))
        ((finSumFinEquiv.symm.prodCongr (.refl n)).trans (.sumProdDistrib _ _ _)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.comp_apply, submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.coe_refl, id_eq]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
  rw [h, matrixNorm_submatrix_equiv, matrixNorm_fromBlocks_zero₁₂_zero₂₁]

private theorem matrixNorm_comp_scalarMulMul_le {k l p q : ℕ} (α : Matrix (Fin p) (Fin k) ℂ)
    (x : Matrix (Fin k) (Fin l) (Matrix m n E)) (β : Matrix (Fin l) (Fin q) ℂ) :
    matrixNorm (Matrix.comp _ _ m n E (scalarMulMul α x β)) ≤
      ‖ofMatrix α‖ * matrixNorm (Matrix.comp _ _ m n E x) * ‖ofMatrix β‖ := by
  classical
  rw [comp_scalarMulMul]
  refine (matrixNorm_scalarMulMul_le _ _ _).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_ofMatrix_kronecker_one_le α)
    (matrixNorm_nonneg _)) (norm_ofMatrix_kronecker_one_le β) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (matrixNorm_nonneg _))

variable (m n E) in
/-- The operator space `M_{m,n}(E)` of matrices over an operator space `E`: the norm of a matrix
of matrices is the norm of the flattened matrix. -/
noncomputable abbrev matrixOperatorSpace :
    letI := matrixNormedAddCommGroup m n E
    letI := matrixNormedSpace m n E
    OperatorSpace (Matrix m n E) :=
  letI := matrixNormedAddCommGroup m n E
  letI := matrixNormedSpace m n E
  { finMatrixNorm := fun k l x ↦ matrixNorm (Matrix.comp (Fin k) (Fin l) m n E x)
    finMatrixNorm_nonneg := fun _ ↦ matrixNorm_nonneg _
    finMatrixNorm_one_one := fun x ↦ by
      rw [norm_matrixNormedAddCommGroup]
      exact matrixNorm_comp_one_one x
    finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ := by exact matrixNorm_comp_fromBlocks_zero₁₂_zero₂₁
    finMatrixNorm_scalarMulMul_le := by exact matrixNorm_comp_scalarMulMul_le }

/-- The norm of a matrix of matrices over an operator space is the norm of the flattened
matrix. -/
theorem matrixNorm_matrix {k l : Type*} [Fintype k] [Fintype l]
    (x : Matrix k l (Matrix m n E)) :
    letI := matrixNormedAddCommGroup m n E
    letI := matrixNormedSpace m n E
    letI := matrixOperatorSpace m n E
    matrixNorm x = matrixNorm (Matrix.comp k l m n E x) :=
  letI := matrixNormedAddCommGroup m n E
  letI := matrixNormedSpace m n E
  letI := matrixOperatorSpace m n E
  -- By definition `finMatrixNorm` of `matrixOperatorSpace m n E` is `matrixNorm` of the flattened
  -- matrix, and flattening `x.submatrix e f` gives the submatrix of the flattened `x` along
  -- `e.prodCongr (.refl m)` and `f.prodCongr (.refl n)`, entry by entry by `rfl`.
  (matrixNorm_def x).trans <| matrixNorm_submatrix_equiv (Matrix.comp k l m n E x)
    ((Fintype.equivFin k).symm.prodCongr (.refl m)) ((Fintype.equivFin l).symm.prodCongr (.refl n))

end Amplification

end OperatorSpace

end TauCeti
