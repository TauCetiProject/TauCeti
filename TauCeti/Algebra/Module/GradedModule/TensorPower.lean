/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Decomposition
public import TauCeti.LinearAlgebra.PiTensorProduct.SumSplit
public import TauCeti.LinearAlgebra.TensorPower.Basic

/-!
# Gradings of tensor powers of a graded module

A grading `G` of a module `V` grades its tensor power `⨂[R]^k V` by total degree
(`TauCeti.InternalGrading.tensorPower`): a pure tensor `v 0 ⊗ ⋯ ⊗ v (k - 1)` of homogeneous vectors
of degrees `p 0, …, p (k - 1)` has degree `p 0 + ⋯ + p (k - 1)`. Its pieces are the total-degree
pieces `TauCeti.PiTensorProduct.totalDegreePiece` of the finite tensor product.

The structure maps of the tensor powers have degree zero for these gradings: the multiplication
`⨂^k V ⊗ ⨂^m V ≅ ⨂^(k + m) V` (`TauCeti.InternalGrading.isHomogeneous_mulEquiv`), the casts
`⨂^k V ≅ ⨂^m V` for `k = m` (`TauCeti.InternalGrading.isHomogeneous_cast`), the identification
`⨂^1 V ≅ V` (`TauCeti.InternalGrading.isHomogeneous_oneEquiv`), and, for any graded module `M`,
the identifications `M ⊗ ⨂^0 V ≅ M`
(`TauCeti.InternalGrading.isHomogeneous_lTensor_isEmptyEquiv_trans_rid`) and
`(M ⊗ ⨂^k V) ⊗ ⨂^m V ≅ M ⊗ ⨂^(k + m) V`
(`TauCeti.InternalGrading.isHomogeneous_assoc_trans_lTensor_mulEquiv`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.InternalGrading

section TensorPower

variable {R V M ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid M]
  [Module R M] [DecidableEq ι] [AddCommMonoid ι] (G : InternalGrading R V ι)

/-- The total-degree grading of the tensor power `⨂[R]^k V` of a graded module: a pure tensor of
homogeneous vectors of degrees `p 0, …, p (k - 1)` has degree `p 0 + ⋯ + p (k - 1)`. -/
def tensorPower (k : ℕ) : InternalGrading R (⨂[R]^k V) ι :=
  ofDecomposition (PiTensorProduct.totalDegreePiece (Fin k) fun _ ↦ G.piece)

/-- The pieces of the grading of a tensor power are the total-degree pieces. -/
@[simp]
theorem tensorPower_piece (k : ℕ) :
    (G.tensorPower k).piece = PiTensorProduct.totalDegreePiece (Fin k) fun _ ↦ G.piece :=
  ofDecomposition_piece _

/-- **The multiplication `⨂^k V ⊗ ⨂^m V ≅ ⨂^(k + m) V` has degree zero**: it concatenates pure
tensors, and the degree of a concatenation is the sum of the degrees. -/
theorem isHomogeneous_mulEquiv (k m : ℕ) :
    LinearMap.IsHomogeneous
      (TensorPower.mulEquiv : ⨂[R]^k V ⊗[R] ⨂[R]^m V ≃ₗ[R] ⨂[R]^(k + m) V).toLinearMap
      ((G.tensorPower k).tensorProduct (G.tensorPower m)).piece (G.tensorPower (k + m)).piece
      0 := by
  rw [LinearMap.isHomogeneous_def]
  intro n z hz
  refine (G.tensorPower k).tensorProduct_piece_le_of_add_eq (G.tensorPower m)
    (C := ((G.tensorPower (k + m)).piece (n + 0)).comap _) (fun p q hpq x hx y hy ↦ ?_) hz
  rw [tensorPower_piece] at hx hy
  rw [Submodule.mem_comap, ← hpq, tensorPower_piece]
  -- `mulEquiv` is `tmulEquiv`, which adds total degrees, followed by a reindexing.
  exact (PiTensorProduct.isHomogeneous_reindex finSumFinEquiv).map_mem
    (PiTensorProduct.tmulEquivDep_mem_totalDegreePiece (ℳ := fun _ ↦ G.piece) hx hy)

/-- The casts `⨂^k V ≅ ⨂^m V`, for `k = m`, have degree zero. -/
theorem isHomogeneous_cast {k m : ℕ} (h : k = m) :
    LinearMap.IsHomogeneous (TensorPower.cast R V h).toLinearMap
      (G.tensorPower k).piece (G.tensorPower m).piece 0 := by
  subst h
  rw [TensorPower.cast_refl, LinearEquiv.refl_toLinearMap]
  exact LinearMap.isHomogeneous_id _

/-- The identification `⨂^1 V ≅ V` has degree zero. -/
theorem isHomogeneous_oneEquiv :
    LinearMap.IsHomogeneous (TauCeti.TensorPower.oneEquiv R V).toLinearMap
      (G.tensorPower 1).piece G.piece 0 := by
  -- `oneEquiv` is `PiTensorProduct.subsingletonEquiv 0`, which preserves total degree.
  have h : (TauCeti.TensorPower.oneEquiv R V).toLinearMap =
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 ↦ V) 0).toLinearMap :=
    PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ by simp
  rw [h, tensorPower_piece]
  exact PiTensorProduct.isHomogeneous_subsingletonEquiv (ℳ := fun _ : Fin 1 ↦ G.piece) 0

/-- For a graded module `M`, the identification `M ⊗ ⨂^0 V ≅ M` has degree zero: `⨂^0 V` is the
scalars, in degree zero. -/
theorem isHomogeneous_lTensor_isEmptyEquiv_trans_rid (F : InternalGrading R M ι) :
    LinearMap.IsHomogeneous
      (((PiTensorProduct.isEmptyEquiv (Fin 0)).lTensor M).trans (TensorProduct.rid R M)).toLinearMap
      (F.tensorProduct (G.tensorPower 0)).piece F.piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro n z hz
  refine F.tensorProduct_piece_le_of_add_eq _ (C := (F.piece (n + 0)).comap _)
    (fun p q hpq x hx y hy ↦ ?_) hz
  rw [tensorPower_piece] at hy
  refine (PiTensorProduct.totalDegreePiece_le_iff (P := (F.piece (n + 0)).comap
    ((((PiTensorProduct.isEmptyEquiv (Fin 0)).lTensor M).trans
      (TensorProduct.rid R M)).toLinearMap ∘ₗ TensorProduct.mk R M _ x))).2 ?_ hy
  rintro r v - rfl
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hpq
  subst hpq
  simpa [PiTensorProduct.isEmptyEquiv_apply_tprod] using hx

/-- For a graded module `M`, the identification `(M ⊗ ⨂^k V) ⊗ ⨂^m V ≅ M ⊗ ⨂^(k + m) V` has degree
zero. -/
theorem isHomogeneous_assoc_trans_lTensor_mulEquiv (F : InternalGrading R M ι) (k m : ℕ) :
    LinearMap.IsHomogeneous
      ((TensorProduct.assoc R M _ _).trans (TensorPower.mulEquiv.lTensor M)).toLinearMap
      ((F.tensorProduct (G.tensorPower k)).tensorProduct (G.tensorPower m)).piece
      (F.tensorProduct (G.tensorPower (k + m))).piece 0 := by
  have h := ((G.isHomogeneous_mulEquiv k m).lTensor F).comp
    (isHomogeneous_assoc F (G.tensorPower k) (G.tensorPower m))
  rw [add_zero, ← LinearEquiv.coe_lTensor, ← LinearEquiv.coe_trans] at h
  exact h

end TensorPower

end TauCeti.InternalGrading
