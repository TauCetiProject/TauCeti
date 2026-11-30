/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CStarMatrix.Block.Basic
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix.Norm
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Operator-norm laws and continuity for block `CStarMatrix` operations

Operator-norm estimates (`norm_blockSum`, `norm_inlNonUnitalStarAlgHom`,
`isometry_inlNonUnitalStarAlgHom`, `norm_inrNonUnitalStarAlgHom`, `isometry_inrNonUnitalStarAlgHom`,
`norm_toBlocks₁₁_le`–`₂₂_le`, `norm_fromBlocks_le`, `norm_amplify`, `norm_amplify_le`) and
`@[fun_prop]` continuity (`Continuous.cstarMatrix_fromBlocks`,
`Continuous.cstarMatrix_toBlocks₁₁`–`₂₂`, `Continuous.cstarMatrix_fromRows`,
`Continuous.cstarMatrix_toRows₁`, `Continuous.cstarMatrix_toRows₂`,
`Continuous.cstarMatrix_fromCols`, `Continuous.cstarMatrix_toCols₁`,
`Continuous.cstarMatrix_toCols₂`, `Continuous.cstarMatrix_blockSum`,
`Continuous.cstarMatrix_amplify`) for `TauCeti.Analysis.CStarAlgebra.CStarMatrix.Block.Basic`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., §4.6 and §5.1; E. C. Lance, *Hilbert
  C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
-/

public section

open scoped ComplexOrder
namespace CStarMatrix
section Norms
variable {k l m n o A : Type*} [Fintype m] [Fintype n] [NonUnitalCStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
section
variable [Fintype l] [Fintype o]
/-- The operator norm of a block-diagonal `CStarMatrix` is the maximum of its block norms. -/
@[simp] theorem norm_blockSum (M : CStarMatrix m l A) (N : CStarMatrix o n A) :
    ‖blockSum M N‖ = max ‖M‖ ‖N‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (le_max_of_le_left (norm_nonneg M))).mp <| by
    have hsq := NonUnitalStarAlgHom.norm_map
      (blockSumNonUnitalStarAlgHom ℂ (m := l) (n := n) (A := A))
      blockSumNonUnitalStarAlgHom_injective (M.conjTranspose * M, N.conjTranspose * N)
    rw [blockSumNonUnitalStarAlgHom_apply, Prod.norm_def] at hsq
    rw [← norm_conjTranspose_mul_self, blockSum_conjTranspose, blockSum_mul, hsq,
      norm_conjTranspose_mul_self, norm_conjTranspose_mul_self]
    exact (max_pow_of_nonneg (norm_nonneg M) (norm_nonneg N) 2).symm
/-- The upper-left corner inclusion `inlNonUnitalStarAlgHom` preserves operator norms. -/
theorem norm_inlNonUnitalStarAlgHom {R : Type*} [Semiring R] [Module R A] (M : CStarMatrix m m A) :
    ‖inlNonUnitalStarAlgHom R n M‖ = ‖M‖ := by
  rw [inlNonUnitalStarAlgHom_apply, norm_blockSum, norm_zero, max_eq_left (norm_nonneg M)]
/-- The upper-left corner inclusion `inlNonUnitalStarAlgHom` is an isometry. -/
theorem isometry_inlNonUnitalStarAlgHom {R : Type*} [Semiring R] [Module R A] :
    Isometry (inlNonUnitalStarAlgHom R n (m := m) (A := A)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_inlNonUnitalStarAlgHom
/-- The lower-right corner inclusion `inrNonUnitalStarAlgHom` preserves operator norms. -/
theorem norm_inrNonUnitalStarAlgHom {R : Type*} [Semiring R] [Module R A] (N : CStarMatrix n n A) :
    ‖inrNonUnitalStarAlgHom R m N‖ = ‖N‖ := by
  rw [inrNonUnitalStarAlgHom_apply, norm_blockSum, norm_zero, max_eq_right (norm_nonneg N)]
/-- The lower-right corner inclusion `inrNonUnitalStarAlgHom` is an isometry. -/
theorem isometry_inrNonUnitalStarAlgHom {R : Type*} [Semiring R] [Module R A] :
    Isometry (inrNonUnitalStarAlgHom R m (n := n) (A := A)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_inrNonUnitalStarAlgHom
section
variable (M : CStarMatrix (m ⊕ o) (l ⊕ n) A)
/-- Extracting the upper-left block does not increase the operator norm. -/
theorem norm_toBlocks₁₁_le : ‖M.toBlocks₁₁‖ ≤ ‖M‖ := by
  classical
  let e : m → m ⊕ o → ℂ := fun i k => if k = .inl i then 1 else 0
  let f : l → l ⊕ n → ℂ := fun j k => if k = .inl j then 1 else 0
  have hcomp : M.toBlocks₁₁ = compress e f M := by
    ext i j; simp [compress_apply, e, f, toBlocks₁₁_apply]
  rw [hcomp]
  exact norm_compress_le (fun t t' h => by simp [e, h.symm])
    (fun t => (Finset.sum_eq_single (.inl t) (fun _ _ h => by simp [e, h]) (by simp)).le.trans_eq
      (by simp [e])) (fun t t' h => by simp [f, h.symm])
    (fun t => (Finset.sum_eq_single (.inl t) (fun _ _ h => by simp [f, h]) (by simp)).le.trans_eq
      (by simp [f])) M
/-- Extracting the upper-right block does not increase the operator norm. -/
theorem norm_toBlocks₁₂_le : ‖M.toBlocks₁₂‖ ≤ ‖M‖ := by
  rw [toBlocks₁₂_eq_toBlocks₁₁_reindexₗ ℂ]; exact (norm_toBlocks₁₁_le _).trans_eq (norm_reindexₗ ..)
/-- Extracting the lower-left block does not increase the operator norm. -/
theorem norm_toBlocks₂₁_le : ‖M.toBlocks₂₁‖ ≤ ‖M‖ := by
  rw [toBlocks₂₁_eq_toBlocks₁₁_reindexₗ ℂ]; exact (norm_toBlocks₁₁_le _).trans_eq (norm_reindexₗ ..)
/-- Extracting the lower-right block does not increase the operator norm. -/
theorem norm_toBlocks₂₂_le : ‖M.toBlocks₂₂‖ ≤ ‖M‖ := by
  rw [toBlocks₂₂_eq_toBlocks₁₁_reindexₗ ℂ]; exact (norm_toBlocks₁₁_le _).trans_eq (norm_reindexₗ ..)
end
/-- Operator norm bound for a four-block `CStarMatrix` via its diagonal and off-diagonal blocks. -/
theorem norm_fromBlocks_le (M₁₁ : CStarMatrix m l A) (M₁₂ : CStarMatrix m n A)
    (M₂₁ : CStarMatrix o l A) (M₂₂ : CStarMatrix o n A) :
    ‖fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ max ‖M₁₁‖ ‖M₂₂‖ + max ‖M₁₂‖ ‖M₂₁‖ := by
  rw [fromBlocks_eq_blockSum_add_reindexₗ ℂ M₁₁ M₁₂ M₂₁ M₂₂]
  exact (norm_add_le _ _).trans (by simp [norm_reindexₗ])
end
/-- Finite block-diagonal amplification over a nonempty index type `k` is isometric. -/
@[simp] theorem norm_amplify [Fintype k] [DecidableEq k] [Nonempty k] (M : CStarMatrix m n A) :
    ‖amplify k M‖ = ‖M‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [← norm_conjTranspose_mul_self, amplify_conjTranspose, amplify_mul,
    ← amplifyNonUnitalStarAlgHom_apply (R := ℂ), NonUnitalStarAlgHom.norm_map
      (amplifyNonUnitalStarAlgHom ℂ k (n := n) (A := A)) amplifyNonUnitalStarAlgHom_injective _,
    norm_conjTranspose_mul_self]
/-- Finite block-diagonal amplification over any finite index type `k` is contractive. -/
theorem norm_amplify_le [Fintype k] [DecidableEq k] (M : CStarMatrix m n A) : ‖amplify k M‖ ≤ ‖M‖ :=
  (isEmpty_or_nonempty k).elim (fun _ => by rw [amplify_of_isEmpty, norm_zero]; exact norm_nonneg M)
    fun _ => (norm_amplify M).le
end Norms

section Continuity
variable {k l m n o X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A]
/-- A four-block `CStarMatrix` family is continuous when each of its four blocks is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_fromBlocks {f₁₁ : X → CStarMatrix m l A}
    {f₁₂ : X → CStarMatrix m n A} {f₂₁ : X → CStarMatrix o l A} {f₂₂ : X → CStarMatrix o n A}
    (hf₁₁ : Continuous f₁₁) (hf₁₂ : Continuous f₁₂) (hf₂₁ : Continuous f₂₁)
    (hf₂₂ : Continuous f₂₂) : Continuous fun x => fromBlocks (f₁₁ x) (f₁₂ x) (f₂₁ x) (f₂₂ x) := by
  simpa only [Function.comp_def, Function.comp_apply, ← ofMatrix_symm_fromBlocks,
    Equiv.apply_symm_apply] using continuous_ofMatrix.comp <|
      (continuous_ofMatrix_symm.comp hf₁₁).matrix_fromBlocks (continuous_ofMatrix_symm.comp hf₁₂)
        (continuous_ofMatrix_symm.comp hf₂₁) (continuous_ofMatrix_symm.comp hf₂₂)
/-- Extracting `toBlocks₁₁` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toBlocks₁₁
    {f : X → CStarMatrix (m ⊕ o) (l ⊕ n) A} (hf : Continuous f) :
    Continuous fun x => (f x).toBlocks₁₁ := by
  have h : Continuous fun x => (ofMatrix.symm (f x)).toBlocks₁₁ :=
    (continuous_ofMatrix_symm.comp hf).matrix_submatrix Sum.inl Sum.inl
  simpa only [Function.comp_def, ← ofMatrix_symm_toBlocks₁₁, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- Extracting `toBlocks₁₂` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toBlocks₁₂
    {f : X → CStarMatrix (m ⊕ o) (l ⊕ n) A} (hf : Continuous f) :
    Continuous fun x => (f x).toBlocks₁₂ := by
  have h : Continuous fun x => (ofMatrix.symm (f x)).toBlocks₁₂ :=
    (continuous_ofMatrix_symm.comp hf).matrix_submatrix Sum.inl Sum.inr
  simpa only [Function.comp_def, ← ofMatrix_symm_toBlocks₁₂, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- Extracting `toBlocks₂₁` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toBlocks₂₁
    {f : X → CStarMatrix (m ⊕ o) (l ⊕ n) A} (hf : Continuous f) :
    Continuous fun x => (f x).toBlocks₂₁ := by
  have h : Continuous fun x => (ofMatrix.symm (f x)).toBlocks₂₁ :=
    (continuous_ofMatrix_symm.comp hf).matrix_submatrix Sum.inr Sum.inl
  simpa only [Function.comp_def, ← ofMatrix_symm_toBlocks₂₁, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- Extracting `toBlocks₂₂` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toBlocks₂₂
    {f : X → CStarMatrix (m ⊕ o) (l ⊕ n) A} (hf : Continuous f) :
    Continuous fun x => (f x).toBlocks₂₂ := by
  have h : Continuous fun x => (ofMatrix.symm (f x)).toBlocks₂₂ :=
    (continuous_ofMatrix_symm.comp hf).matrix_submatrix Sum.inr Sum.inr
  simpa only [Function.comp_def, ← ofMatrix_symm_toBlocks₂₂, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- A row-stacked `CStarMatrix` family is continuous when both row blocks are continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_fromRows {f₁ : X → CStarMatrix m l A}
    {f₂ : X → CStarMatrix o l A} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous fun x => fromRows (f₁ x) (f₂ x) := by
  have h : Continuous fun x => Matrix.fromRows (ofMatrix.symm (f₁ x)) (ofMatrix.symm (f₂ x)) :=
    continuous_matrix fun i j => match i with
      | .inl i => by
        simpa only [Matrix.fromRows_apply_inl, Function.comp_apply] using
          (continuous_ofMatrix_symm.comp hf₁).matrix_elem i j
      | .inr i => by
        simpa only [Matrix.fromRows_apply_inr, Function.comp_apply] using
          (continuous_ofMatrix_symm.comp hf₂).matrix_elem i j
  simpa only [Function.comp_def, ← ofMatrix_symm_fromRows, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- Extracting the upper row block `toRows₁` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toRows₁ {f : X → CStarMatrix (m ⊕ o) l A}
    (hf : Continuous f) : Continuous fun x => (f x).toRows₁ := by
  have h : Continuous fun x => (ofMatrix.symm (f x)).toRows₁ :=
    (continuous_ofMatrix_symm.comp hf).matrix_submatrix Sum.inl id
  simpa only [Function.comp_def, ← ofMatrix_symm_toRows₁, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- Extracting the lower row block `toRows₂` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toRows₂ {f : X → CStarMatrix (m ⊕ o) l A}
    (hf : Continuous f) : Continuous fun x => (f x).toRows₂ := by
  have h : Continuous fun x => (ofMatrix.symm (f x)).toRows₂ :=
    (continuous_ofMatrix_symm.comp hf).matrix_submatrix Sum.inr id
  simpa only [Function.comp_def, ← ofMatrix_symm_toRows₂, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- A column-stacked `CStarMatrix` family is continuous when both column blocks are continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_fromCols {f₁ : X → CStarMatrix m l A}
    {f₂ : X → CStarMatrix m n A} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous fun x => fromCols (f₁ x) (f₂ x) := by
  have h : Continuous fun x => Matrix.fromCols (ofMatrix.symm (f₁ x)) (ofMatrix.symm (f₂ x)) :=
    continuous_matrix fun i j => match j with
      | .inl j => by
        simpa only [Matrix.fromCols_apply_inl, Function.comp_apply] using
          (continuous_ofMatrix_symm.comp hf₁).matrix_elem i j
      | .inr j => by
        simpa only [Matrix.fromCols_apply_inr, Function.comp_apply] using
          (continuous_ofMatrix_symm.comp hf₂).matrix_elem i j
  simpa only [Function.comp_def, ← ofMatrix_symm_fromCols, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- Extracting the left column block `toCols₁` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toCols₁ {f : X → CStarMatrix m (l ⊕ n) A}
    (hf : Continuous f) : Continuous fun x => (f x).toCols₁ := by
  have h : Continuous fun x => (ofMatrix.symm (f x)).toCols₁ :=
    (continuous_ofMatrix_symm.comp hf).matrix_submatrix id Sum.inl
  simpa only [Function.comp_def, ← ofMatrix_symm_toCols₁, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- Extracting the right column block `toCols₂` of a continuous family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_toCols₂ {f : X → CStarMatrix m (l ⊕ n) A}
    (hf : Continuous f) : Continuous fun x => (f x).toCols₂ := by
  have h : Continuous fun x => (ofMatrix.symm (f x)).toCols₂ :=
    (continuous_ofMatrix_symm.comp hf).matrix_submatrix id Sum.inr
  simpa only [Function.comp_def, ← ofMatrix_symm_toCols₂, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
/-- A block-diagonal `CStarMatrix` family is continuous when both diagonal blocks are continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_blockSum {f : X → CStarMatrix m l A}
    {g : X → CStarMatrix o n A} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => blockSum (f x) (g x) := by
  simp only [blockSum_def]; exact hf.cstarMatrix_fromBlocks continuous_const continuous_const hg
/-- Finite block-diagonal amplification of a continuous `CStarMatrix` family is continuous. -/
@[fun_prop] theorem _root_.Continuous.cstarMatrix_amplify [DecidableEq k]
    {f : X → CStarMatrix m n A} (hf : Continuous f) : Continuous fun x => amplify k (f x) := by
  have h : Continuous fun x =>
      (Matrix.blockDiagonal fun _ : k => ofMatrix.symm (f x)).reindex
        (.prodComm m k) (.prodComm n k) :=
    (continuous_pi fun _ => continuous_ofMatrix_symm.comp hf).matrix_blockDiagonal.matrix_reindex
      (.prodComm m k) (.prodComm n k)
  simpa only [Function.comp_def, ← ofMatrix_symm_amplify, Equiv.apply_symm_apply] using
    continuous_ofMatrix.comp h
end Continuity
end CStarMatrix
