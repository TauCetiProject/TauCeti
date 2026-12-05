/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Euclidean outer products

The bilinear map `TauCeti.outer` forms rectangular tensors from independently indexed Euclidean
spaces. Its norm is the product of the norms of its factors. `TauCeti.transpose2` swaps the two
index sets isometrically. The abbreviations `TauCeti.Vec` and `TauCeti.Ten2` specialize these
spaces to vectors and second-level tensors used in rough paths.

The construction transports Mathlib's `vecMulVecBilin` through `WithLp.linearEquiv`
and `LinearEquiv.curry`, so the tensor norm is the Hilbert–Schmidt norm.
-/

public section

noncomputable section

namespace TauCeti

/-- The Euclidean space `ℝ^d` in which rough paths take their values. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Second-level tensors over `ℝ^d`, with the Hilbert–Schmidt norm. -/
abbrev Ten2 (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The outer product, with coordinates `x i * y j`, as a continuous bilinear map. -/
def outer : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ →L[ℝ]
    EuclideanSpace ℝ (ι × κ) :=
  (((vecMulVecBilin ℝ ℝ).compl₁₂
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap).compr₂
    (((WithLp.linearEquiv 2 ℝ (ι × κ → ℝ)).symm.toLinearMap).comp
      (LinearEquiv.curry ℝ ℝ ι κ).symm.toLinearMap)).toContinuousBilinearMap

@[simp]
theorem outer_apply (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (ij : ι × κ) :
    outer x y ij = x ij.1 * y ij.2 :=
  (rfl)

/-- The Hilbert–Schmidt norm of an outer product is the product of the Euclidean norms. -/
@[simp]
theorem norm_outer (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ‖outer x y‖ = ‖x‖ * ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

/-- Transposition of a rectangular Euclidean tensor, as a linear isometric equivalence. -/
def transpose2 : EuclideanSpace ℝ (ι × κ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (κ × ι) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm ι κ)

@[simp]
theorem transpose2_apply (A : EuclideanSpace ℝ (ι × κ)) (ij : κ × ι) :
    transpose2 A ij = A ij.swap :=
  (rfl)

@[simp]
theorem transpose2_transpose2 (A : EuclideanSpace ℝ (ι × κ)) : transpose2 (transpose2 A) = A := by
  ext ij
  simp

@[simp]
theorem transpose2_symm :
    (transpose2 : EuclideanSpace ℝ (ι × κ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (κ × ι)).symm = transpose2 := by
  ext A : 1
  rw [LinearIsometryEquiv.symm_apply_eq, transpose2_transpose2]

/-- Transposition interchanges the factors of an outer product. -/
@[simp]
theorem transpose2_outer (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    transpose2 (outer x y) = outer y x := by
  ext ij
  simp [mul_comm]

end TauCeti
