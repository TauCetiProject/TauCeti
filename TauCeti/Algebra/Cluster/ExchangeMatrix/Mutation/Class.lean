/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.Data.Matrix.Block

/-!
# Mutation classes: block diagonal decomposition and relabelling

The full mutation class of a block diagonal matrix is the product of the mutation classes
of its blocks, embedded by the block diagonal construction. Arbitrary interleaved words
project to words in the two blocks; conversely any pair of block words can be realized by
concatenating their inclusions. Consequently the full class is finite exactly when both
component classes are finite, and its cardinality is their product.

The projection and realization use `TauCeti.matrixMutationWord_fromBlocks` and its
`_inl` and `_inr` specializations in `ExchangeMatrix.Word.Basic`. For rectangular matrices,
a nonnegative uniform bound on absolute principal-entry products at distinct mutable indices
holds exactly when it holds in each block.
This reduces the product-bound part of two-finiteness to components; for skew-symmetrizable
exchange matrices the sign condition is already ensured. These statements concern matrix
mutation classes,
not finiteness of the set of cluster variables. They allow empty and infinite index types
and do not require skew-symmetrizability.

Applying a mutation word leaves a rectangular matrix mutation class unchanged
(`TauCeti.range_matrixMutationWord_matrixMutationWord`), and simultaneous relabelling of a square
integer matrix commutes with taking its mutation class
(`TauCeti.range_matrixMutationWord_refl_submatrix_equiv`). Consequently, the mutation class of a
square integer matrix equals the simultaneous relabelling of another along a fixed equivalence `e`
exactly when the first matrix is the `e`-relabelling of some mutation of the second
(`TauCeti.range_matrixMutationWord_eq_image_submatrix_iff`), and the two mutation classes agree up
to simultaneous relabelling accordingly (`TauCeti.exists_equiv_range_matrixMutationWord_eq_iff`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), Theorems 1.8 and 7.1.
-/

public section

namespace TauCeti

open Matrix

variable {I₁ I₂ K₁ K₂ : Type*} [DecidableEq I₁] [DecidableEq I₂]
  [DecidableEq K₁] [DecidableEq K₂]
  (row₁ : K₁ ↪ I₁) (row₂ : K₂ ↪ I₂) (B₁ : Matrix I₁ K₁ ℤ) (B₂ : Matrix I₂ K₂ ℤ)

/-- The full mutation class of a block sum realizes every pair of component mutations. -/
theorem range_matrixMutationWord_fromBlocks :
    Set.range (matrixMutationWord (row₁.sumMap row₂) (Matrix.fromBlocks B₁ 0 0 B₂)) =
      (fun p : Matrix I₁ K₁ ℤ × Matrix I₂ K₂ ℤ ↦ Matrix.fromBlocks p.1 0 0 p.2) ''
        (Set.range (matrixMutationWord row₁ B₁) ×ˢ Set.range (matrixMutationWord row₂ B₂)) := by
  ext C
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(matrixMutationWord row₁ B₁ (w.filterMap Sum.getLeft?),
      matrixMutationWord row₂ B₂ (w.filterMap Sum.getRight?)),
      ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    exact (matrixMutationWord_fromBlocks row₁ row₂ B₁ B₂ w).symm
  · rintro ⟨⟨C₁, C₂⟩, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
    refine ⟨u.map Sum.inl ++ v.map Sum.inr, ?_⟩
    rw [matrixMutationWord_append, matrixMutationWord_fromBlocks_inl,
      matrixMutationWord_fromBlocks_inr]

/-- A block sum has a finite mutation class exactly when both component classes are finite. -/
@[simp]
theorem finite_range_matrixMutationWord_fromBlocks_iff :
    (Set.range (matrixMutationWord (row₁.sumMap row₂)
      (Matrix.fromBlocks B₁ 0 0 B₂))).Finite ↔
      (Set.range (matrixMutationWord row₁ B₁)).Finite ∧
        (Set.range (matrixMutationWord row₂ B₂)).Finite := by
  rw [range_matrixMutationWord_fromBlocks row₁ row₂ B₁ B₂,
    Set.finite_image_iff (Matrix.fromBlocks₁₁₂₂_injective 0 0).injOn, Set.finite_prod]
  simp only [(Set.range_nonempty (matrixMutationWord row₁ B₁)).ne_empty,
    (Set.range_nonempty (matrixMutationWord row₂ B₂)).ne_empty, or_false]

/-- Extended cardinality of a block mutation class is the product of its component
cardinalities, retaining infinite values. -/
@[simp]
theorem encard_range_matrixMutationWord_fromBlocks :
    (Set.range (matrixMutationWord (row₁.sumMap row₂)
      (Matrix.fromBlocks B₁ 0 0 B₂))).encard =
      (Set.range (matrixMutationWord row₁ B₁)).encard *
        (Set.range (matrixMutationWord row₂ B₂)).encard := by
  rw [range_matrixMutationWord_fromBlocks row₁ row₂ B₁ B₂,
    (Matrix.fromBlocks₁₁₂₂_injective 0 0).encard_image, Set.encard_prod]

/-- Natural cardinality of a block mutation class is the product of its component
cardinalities, with Mathlib's zero convention for infinite sets. -/
@[simp]
theorem ncard_range_matrixMutationWord_fromBlocks :
    (Set.range (matrixMutationWord (row₁.sumMap row₂)
      (Matrix.fromBlocks B₁ 0 0 B₂))).ncard =
      (Set.range (matrixMutationWord row₁ B₁)).ncard *
        (Set.range (matrixMutationWord row₂ B₂)).ncard := by
  simpa only [Set.ncard_def, ENat.toNat_mul] using
    congrArg ENat.toNat (encard_range_matrixMutationWord_fromBlocks row₁ row₂ B₁ B₂)

/-- A nonnegative uniform bound on absolute principal-entry products at distinct mutable indices
in a rectangular block mutation class holds exactly when it holds in both components.
Bound three gives the product-bound part of two-finiteness.
Skew-symmetrizability supplies the sign condition. -/
theorem forall_abs_matrixMutationWord_mul_le_fromBlocks_iff (bound : ℤ) (hbound : 0 ≤ bound) :
    (∀ w : List (K₁ ⊕ K₂), ∀ i j, i ≠ j →
      |matrixMutationWord (row₁.sumMap row₂) (fromBlocks B₁ 0 0 B₂) w
          ((row₁.sumMap row₂) i) j *
        matrixMutationWord (row₁.sumMap row₂) (fromBlocks B₁ 0 0 B₂) w
          ((row₁.sumMap row₂) j) i| ≤ bound) ↔
      (∀ w : List K₁, ∀ i j, i ≠ j →
        |matrixMutationWord row₁ B₁ w (row₁ i) j *
          matrixMutationWord row₁ B₁ w (row₁ j) i| ≤ bound) ∧
      (∀ w : List K₂, ∀ i j, i ≠ j →
        |matrixMutationWord row₂ B₂ w (row₂ i) j *
          matrixMutationWord row₂ B₂ w (row₂ j) i| ≤ bound) := by
  rw [← Set.forall_mem_range
    (f := matrixMutationWord (row₁.sumMap row₂) (fromBlocks B₁ 0 0 B₂))
    (p := fun C : Matrix (I₁ ⊕ I₂) (K₁ ⊕ K₂) ℤ ↦ ∀ i j, i ≠ j →
      |C ((row₁.sumMap row₂) i) j * C ((row₁.sumMap row₂) j) i| ≤ bound)]
  rw [range_matrixMutationWord_fromBlocks row₁ row₂ B₁ B₂,
    Set.forall_mem_image, Set.forall_prod_set]
  simp_rw [Function.Embedding.coe_sumMap,
    forall_abs_mul_le_fromBlocks_zero₁₂_zero₂₁_iff _ _ row₁ row₂ bound hbound]
  simp only [Set.forall_mem_range, forall_and, forall_const]

/-- Applying a mutation word does not change the mutation class of a rectangular integer matrix. -/
@[simp]
theorem range_matrixMutationWord_matrixMutationWord {I K : Type*} [DecidableEq I] [DecidableEq K]
    (row : K ↪ I) (B : Matrix I K ℤ) (u : List K) :
    Set.range (matrixMutationWord row (matrixMutationWord row B u)) =
      Set.range (matrixMutationWord row B) := by
  ext C
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨u ++ w, matrixMutationWord_append row B u w⟩
  · rintro ⟨w, rfl⟩
    refine ⟨u.reverse ++ w, ?_⟩
    rw [matrixMutationWord_append, matrixMutationWord_matrixMutationWord_reverse]

section RelabelledClass

/-- Simultaneous relabelling of a square integer matrix along an equivalence commutes with taking
its mutation class. -/
theorem range_matrixMutationWord_refl_submatrix_equiv (e : K₁ ≃ K₂) (B : Matrix K₂ K₂ ℤ) :
    Set.range (matrixMutationWord (Function.Embedding.refl K₁) (B.submatrix e e)) =
      (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
        Set.range (matrixMutationWord (Function.Embedding.refl K₂) B) := by
  ext M
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨matrixMutationWord (Function.Embedding.refl K₂) B (w.map e), ⟨_, rfl⟩,
      (matrixMutationWord_submatrix e.injective (fun _ ↦ rfl) B w).symm⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w.map e.symm, matrixMutationWord_refl_submatrix_equiv_map_symm e B w⟩

/-- The mutation class of `B₁` equals the simultaneous relabelling along `e` of the mutation class
of `B₂` iff `B₁` equals the simultaneous relabelling along `e` of some mutation of `B₂`. -/
theorem range_matrixMutationWord_eq_image_submatrix_iff (e : K₁ ≃ K₂)
    (B₁ : Matrix K₁ K₁ ℤ) (B₂ : Matrix K₂ K₂ ℤ) :
    Set.range (matrixMutationWord (Function.Embedding.refl K₁) B₁) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂) ↔
      ∃ w : List K₂,
        B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e := by
  constructor
  · intro he
    have hmem : B₁ ∈ (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
        Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂) := by
      rw [← he]
      exact ⟨[], matrixMutationWord_nil _ _⟩
    obtain ⟨_, ⟨w, rfl⟩, hB₁⟩ := hmem
    exact ⟨w, hB₁.symm⟩
  · rintro ⟨w, rfl⟩
    rw [range_matrixMutationWord_refl_submatrix_equiv,
      range_matrixMutationWord_matrixMutationWord]

/-- Two square integer matrix mutation classes agree up to simultaneous relabelling iff `B₁` equals
a simultaneous relabelling of some mutation of `B₂`. -/
theorem exists_equiv_range_matrixMutationWord_eq_iff (B₁ : Matrix K₁ K₁ ℤ) (B₂ : Matrix K₂ K₂ ℤ) :
    (∃ e : K₁ ≃ K₂, Set.range (matrixMutationWord (Function.Embedding.refl K₁) B₁) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂)) ↔
      ∃ (e : K₁ ≃ K₂) (w : List K₂),
        B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e :=
  exists_congr fun e ↦ range_matrixMutationWord_eq_image_submatrix_iff e B₁ B₂

end RelabelledClass

end TauCeti
