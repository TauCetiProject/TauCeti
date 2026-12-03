/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.IceQuiver.Weighted

/-!
# Relabelling weighted ice quivers

Compatible equivalences of the ambient vertices and mutable directions relabel a weighted ice
quiver. The full rational matrix and all chosen weights are transported together, including
weights and arrows between frozen vertices. Relabelling is an equivalence, commutes with the
underlying extended exchange matrix, and commutes with mutation. No finiteness of either index
set is required.

This is the relabelling of weighted seeds used in Fock and Goncharov, *Cluster X-varieties,
amalgamation, and Poisson–Lie groups*, §§2.1–2.2.
-/

public section

namespace TauCeti.WeightedIceQuiver

variable {I K I' K' I'' K'' : Type*} {row : K ↪ I} {row' : K' ↪ I'} {row'' : K'' ↪ I''}

namespace IsFullMatrix

/-- A full matrix restricts along arbitrary compatible maps of ambient and mutable indices.
Neither map needs to be injective. -/
protected theorem submatrix {s : I → ℤ} {M : Matrix I I ℚ} (hM : IsFullMatrix row s M)
    (f : I' → I) (g : K' → K) (h : ∀ k, f (row' k) = row (g k)) :
    IsFullMatrix row' (s ∘ f) (M.submatrix f f) := by
  refine ⟨hM.isSkewSymmetrizer.submatrix f, ?_, ?_⟩
  · intro k j
    simpa only [Matrix.submatrix_apply, h] using hM.exists_intCast_eq_row (g k) (f j)
  · intro i k
    simpa only [Matrix.submatrix_apply, h] using hM.exists_intCast_eq_col (f i) (g k)

end IsFullMatrix

private noncomputable def reindexFun (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (q : WeightedIceQuiver row) :
    WeightedIceQuiver row' :=
  ofFullMatrix (q.weight ∘ eI.symm) (q.fullMatrix.submatrix eI.symm eI.symm)
    (q.isFullMatrix.submatrix eI.symm eK.symm (fun k ↦ by
      simp [Equiv.symm_apply_eq, h]))

/-- Simultaneously relabel all vertices and mutable directions, preserving the full matrix
and its chosen weights. Frozen vertices are relabelled automatically. -/
noncomputable def reindex (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) : WeightedIceQuiver row ≃ WeightedIceQuiver row' where
  toFun := reindexFun eI eK h
  invFun := reindexFun eI.symm eK.symm (fun k ↦ by simp [Equiv.symm_apply_eq, h])
  left_inv q := by
    apply ext_weight_fullMatrix
    · simp [reindexFun, Function.comp_def]
    · simp [reindexFun, Matrix.submatrix_submatrix]
  right_inv q := by
    apply ext_weight_fullMatrix
    · simp [reindexFun, Function.comp_def]
    · simp [reindexFun, Matrix.submatrix_submatrix]

/-- Relabelling transports every vertex weight. -/
@[simp]
theorem weight_reindex (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (q : WeightedIceQuiver row) :
    (reindex eI eK h q).weight = q.weight ∘ eI.symm := by
  change (reindexFun eI eK h q).weight = _
  exact weight_ofFullMatrix _ _ _

/-- Relabelling transports the whole rational full matrix. -/
@[simp]
theorem fullMatrix_reindex (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (q : WeightedIceQuiver row) :
    (reindex eI eK h q).fullMatrix = q.fullMatrix.submatrix eI.symm eI.symm := by
  change (reindexFun eI eK h q).fullMatrix = _
  exact fullMatrix_ofFullMatrix _ _ _

/-- The inverse relabelling uses the inverse vertex and mutable equivalences. -/
@[simp]
theorem reindex_symm (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) :
    (reindex eI eK h).symm =
      reindex eI.symm eK.symm (fun k ↦ by simp [Equiv.symm_apply_eq, h]) := by
  apply Equiv.ext
  intro q
  rfl

/-- Relabelling commutes with forgetting the frozen weights and the frozen rational block. -/
@[simp]
theorem toExchangeMatrix_reindex (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (q : WeightedIceQuiver row) :
    (reindex eI eK h q).toExchangeMatrix =
      ExchangeMatrix.reindex eI eK h q.toExchangeMatrix := by
  have hr (k : K') : eI.symm (row' k) = row (eK.symm k) := by
    simp [Equiv.symm_apply_eq, h]
  ext i k
  · apply Int.cast_injective (α := ℚ)
    rw [← fullMatrix_apply_col, fullMatrix_reindex, Matrix.submatrix_apply, hr]
    simp
  · rw [← weight_row, weight_reindex, Function.comp_apply, hr]
    simp

/-- Identity relabelling leaves a weighted ice quiver unchanged. -/
@[simp]
theorem reindex_refl (h : ∀ k, Equiv.refl I (row k) = row (Equiv.refl K k)) :
    reindex (Equiv.refl I) (Equiv.refl K) h = Equiv.refl (WeightedIceQuiver row) := by
  apply Equiv.ext
  intro q
  apply ext_weight_fullMatrix <;> simp

/-- Successive relabellings compose. -/
@[simp]
theorem reindex_trans (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (eI' : I' ≃ I'') (eK' : K' ≃ K'')
    (h' : ∀ k, eI' (row' k) = row'' (eK' k)) :
    (reindex eI eK h).trans (reindex eI' eK' h') =
      reindex (eI.trans eI') (eK.trans eK') (fun k ↦ by simp [h, h']) := by
  apply Equiv.ext
  intro q
  apply ext_weight_fullMatrix
  · simp [Function.comp_def]
  · simp [Matrix.submatrix_submatrix, Function.comp_def]

/-- Integrality of the full row and column at a vertex is invariant under relabelling. -/
@[simp]
theorem isIntegralAt_reindex_iff (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (q : WeightedIceQuiver row) (i : I') :
    (reindex eI eK h q).IsIntegralAt i ↔ q.IsIntegralAt (eI.symm i) := by
  simp only [isIntegralAt_iff, fullMatrix_reindex, Matrix.submatrix_apply]
  exact (eI.symm.surjective.forall (p := fun j ↦
    (∃ n : ℤ, (n : ℚ) = q.fullMatrix (eI.symm i) j) ∧
      ∃ n : ℤ, (n : ℚ) = q.fullMatrix j (eI.symm i))).symm

/-- Relabelling commutes with mutation at the corresponding mutable vertex. -/
theorem mutation_reindex [DecidableEq I] [DecidableEq I'] (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (q : WeightedIceQuiver row) (k : K) :
    (reindex eI eK h q).mutation (eK k) = reindex eI eK h (q.mutation k) := by
  apply ext_weight_fullMatrix (by simp)
  rw [fullMatrix_mutation, fullMatrix_reindex, fullMatrix_reindex, fullMatrix_mutation]
  rw [matrixMutation_submatrix (row := Function.Embedding.refl I)
    (row' := Function.Embedding.refl I') (f := eI.symm) (g := eI.symm)
    eI.symm.injective (fun _ ↦ rfl)]
  simp [← h]

end TauCeti.WeightedIceQuiver
