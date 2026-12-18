/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Normalization
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# Conley–Zehnder indices of hyperbolic paths and rotation loops of `2 × 2` matrices

This file computes the Conley–Zehnder index of two model paths in
`TauCeti.GLSymplectic (Fin 1) ℝ`, the symplectic `2 × 2` matrices indexed by `Fin 1 ⊕ Fin 1`.

* **The positive hyperbolic path.** `TauCeti.GLSymplectic.hyperbolic x` is the symplectic matrix
  `[[cosh x, sinh x], [sinh x, cosh x]]`, and `TauCeti.GLSymplectic.hyperbolicPath x` is the path
  `t ↦ hyperbolic (x t)` from the identity. No matrix on it has the eigenvalue `-1`, and the
  symmetric matrix `Ψᵀ J - J Ψ` of `Ψ = hyperbolic y` is `diag (2 sinh y, -2 sinh y)`, of
  signature zero. By the signature formula
  (`TauCeti.GLSymplectic.conleyZehnderIndex_eq_signature_sub_of_isUnit_det_add_one`) the path has
  index `0` (`TauCeti.GLSymplectic.conleyZehnderIndex_hyperbolicPath`).
* **Rotation loops.** For even `k`, the realified rotation path `t ↦ e^(i k π t)` is a loop at the
  identity of `k / 2` turns, `TauCeti.GLSymplectic.rotationLoop`. By the computation on rotations
  `TauCeti.GLSymplectic.conleyZehnderIndex_map_ofUnitary_diagonalExpPath` it has index `-k`
  (`TauCeti.GLSymplectic.conleyZehnderIndex_rotationLoop`).

Reindexed from `Fin 1 ⊕ Fin 1` to `Fin 2` by `finSumFinEquiv`, the matrices on these paths are
the hyperbolic matrices (`TauCeti.GLSymplectic.reindex_coe_hyperbolic`) and the rotation matrices
(`TauCeti.GLSymplectic.reindex_coe_map_ofUnitary_diagonalExpPath_apply`), and `det (1 - Ψ)` is
`2 - 2 cosh x` and `2 - 2 cos (b t)` respectively
(`TauCeti.GLSymplectic.det_one_sub_coe_hyperbolic`,
`TauCeti.GLSymplectic.det_one_sub_coe_map_ofUnitary_diagonalExpPath_apply`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Section 2.4.
-/

public section

noncomputable section

open Matrix Complex

namespace TauCeti

namespace GLSymplectic

/-! ### `2 × 2` matrices indexed by `Fin 1 ⊕ Fin 1` -/

/-- Reindexed to `Fin 2`, the block matrix of four `1 × 1` blocks is the matrix of their entries. -/
private theorem reindex_fromBlocks_finOne {R : Type*} (p q r s : R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks !![p] !![q] !![r] !![s]) =
      !![p, q; r, s] := by
  have h₀ : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have h₁ : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reindex_apply, h₀, h₁]

/-- `det (1 - M)` for a matrix `M` that reads `[[p, q], [r, s]]` on `Fin 2`. -/
private theorem det_one_sub_of_reindex_eq {R : Type*} [CommRing R]
    {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R} {p q r s : R}
    (h : reindex finSumFinEquiv finSumFinEquiv M = !![p, q; r, s]) :
    (1 - M).det = (1 - p) * (1 - s) - q * r := by
  rw [← det_reindex_self finSumFinEquiv, ← coe_reindexAlgEquiv R R, map_sub, map_one,
    coe_reindexAlgEquiv, h, det_fin_two]
  simp

/-- `det (M + 1)` for a matrix `M` that reads `[[p, q], [r, s]]` on `Fin 2`. -/
private theorem det_add_one_of_reindex_eq {R : Type*} [CommRing R]
    {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R} {p q r s : R}
    (h : reindex finSumFinEquiv finSumFinEquiv M = !![p, q; r, s]) :
    (M + 1).det = (p + 1) * (s + 1) - q * r := by
  rw [← det_reindex_self finSumFinEquiv, ← coe_reindexAlgEquiv R R, map_add, map_one,
    coe_reindexAlgEquiv, h, det_fin_two]
  simp

/-! ### The positive hyperbolic path -/

/-- The matrix `[[cosh x, sinh x], [sinh x, cosh x]]`, indexed by `Fin 1 ⊕ Fin 1`. -/
private def hypMatrix (x : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks !![Real.cosh x] !![Real.sinh x] !![Real.sinh x] !![Real.cosh x]

private theorem reindex_hypMatrix (x : ℝ) :
    reindex finSumFinEquiv finSumFinEquiv (hypMatrix x) =
      !![Real.cosh x, Real.sinh x; Real.sinh x, Real.cosh x] :=
  reindex_fromBlocks_finOne _ _ _ _

private theorem hypMatrix_mul (x y : ℝ) : hypMatrix x * hypMatrix y = hypMatrix (x + y) := by
  refine (reindexAlgEquiv ℝ ℝ finSumFinEquiv).injective ?_
  rw [map_mul, coe_reindexAlgEquiv, reindex_hypMatrix, reindex_hypMatrix, reindex_hypMatrix,
    mul_fin_two, Real.cosh_add, Real.sinh_add]
  congr 1
  ring_nf

private theorem hypMatrix_zero : hypMatrix 0 = 1 := by
  refine (reindexAlgEquiv ℝ ℝ finSumFinEquiv).injective ?_
  rw [map_one, coe_reindexAlgEquiv, reindex_hypMatrix, Real.cosh_zero, Real.sinh_zero,
    one_fin_two]

/-- `hypMatrix x` as an invertible matrix, with inverse `hypMatrix (-x)`. -/
private def hypUnit (x : ℝ) : GL (Fin 1 ⊕ Fin 1) ℝ where
  val := hypMatrix x
  inv := hypMatrix (-x)
  val_inv := by rw [hypMatrix_mul, add_neg_cancel, hypMatrix_zero]
  inv_val := by rw [hypMatrix_mul, neg_add_cancel, hypMatrix_zero]

private theorem coe_hypUnit (x : ℝ) :
    ((hypUnit x : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      hypMatrix x :=
  rfl

private theorem hypUnit_mem (x : ℝ) : hypUnit x ∈ GLSymplectic (Fin 1) ℝ := by
  rw [mem_iff_mem_symplecticGroup, mem_symplecticGroup_iff_det_eq_one,
    ← det_reindex_self finSumFinEquiv, coe_hypUnit, reindex_hypMatrix, det_fin_two_of, ← sq, ← sq,
    Real.cosh_sq_sub_sinh_sq]

/-- The positive hyperbolic symplectic matrix `[[cosh x, sinh x], [sinh x, cosh x]]`. -/
def hyperbolic (x : ℝ) : GLSymplectic (Fin 1) ℝ :=
  ⟨hypUnit x, hypUnit_mem x⟩

private theorem coe_hyperbolic (x : ℝ) :
    ((hyperbolic x : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      hypMatrix x :=
  rfl

/-- Read on `Fin 2`, `TauCeti.GLSymplectic.hyperbolic x` is
`[[cosh x, sinh x], [sinh x, cosh x]]`. -/
theorem reindex_coe_hyperbolic (x : ℝ) :
    reindex finSumFinEquiv finSumFinEquiv
        ((hyperbolic x : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      !![Real.cosh x, Real.sinh x; Real.sinh x, Real.cosh x] := by
  rw [coe_hyperbolic, reindex_hypMatrix]

@[simp]
theorem hyperbolic_zero : hyperbolic 0 = 1 :=
  Subtype.ext (Units.ext hypMatrix_zero)

theorem hyperbolic_add (x y : ℝ) : hyperbolic (x + y) = hyperbolic x * hyperbolic y :=
  Subtype.ext (Units.ext (hypMatrix_mul x y).symm)

theorem continuous_hyperbolic : Continuous hyperbolic := by
  have h : Continuous hypMatrix := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [hypMatrix, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, cons_val',
        cons_val_fin_one] <;> fun_prop
  exact Continuous.subtype_mk ((Units.continuous_iff (f := hypUnit)).2 ⟨h, h.comp continuous_neg⟩) _

/-- `det (1 - hyperbolic x) = 2 - 2 cosh x`, negative for `x ≠ 0`. -/
theorem det_one_sub_coe_hyperbolic (x : ℝ) :
    (1 - ((hyperbolic x : GL (Fin 1 ⊕ Fin 1) ℝ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det = 2 - 2 * Real.cosh x := by
  rw [det_one_sub_of_reindex_eq (reindex_coe_hyperbolic x)]
  linear_combination Real.cosh_sq_sub_sinh_sq x

/-- The path `t ↦ hyperbolic (x t)`, `t ∈ [0, 1]`, of positive hyperbolic symplectic matrices. -/
def hyperbolicPath (x : ℝ) : Path 1 (hyperbolic x) where
  toFun t := hyperbolic (x * t)
  continuous_toFun := continuous_hyperbolic.comp (continuous_const.mul continuous_subtypeVal)
  source' := by simp
  target' := by simp

@[simp]
theorem hyperbolicPath_apply (x : ℝ) (t : unitInterval) :
    hyperbolicPath x t = hyperbolic (x * t) :=
  (rfl)

/-- The matrix `Ψᵀ J - J Ψ` of `Ψ = hypMatrix y` is `diag (2 sinh y, -2 sinh y)`. -/
private theorem hypMatrix_transpose_mul_J_sub (y : ℝ) :
    (hypMatrix y)ᵀ * J (Fin 1) ℝ - J (Fin 1) ℝ * hypMatrix y =
      diagonal (Sum.elim (fun _ ↦ 2 * Real.sinh y) fun _ ↦ -(2 * Real.sinh y)) := by
  ext (i | i) (j | j) <;>
    simp [hypMatrix, J, fromBlocks_transpose, fromBlocks_multiply, Fin.fin_one_eq_zero i,
      Fin.fin_one_eq_zero j] <;>
    ring

private theorem signature_hypMatrix_transpose_mul_J_sub (y : ℝ) :
    signature ((hypMatrix y)ᵀ * J (Fin 1) ℝ - J (Fin 1) ℝ * hypMatrix y) = 0 := by
  rw [hypMatrix_transpose_mul_J_sub, signature_diagonal, Fintype.sum_sum_type]
  rcases lt_trichotomy (Real.sinh y) 0 with h | h | h
  · have h₁ : ¬0 < 2 * Real.sinh y := by linarith
    have h₂ : 2 * Real.sinh y < 0 := by linarith
    have h₃ : 0 < -(2 * Real.sinh y) := by linarith
    simp [h₁, h₂, h₃]
  · simp [h]
  · have h₁ : 0 < 2 * Real.sinh y := by linarith
    have h₂ : ¬0 < -(2 * Real.sinh y) := by linarith
    have h₃ : -(2 * Real.sinh y) < 0 := by linarith
    simp [h₁, h₂, h₃]

/-- **The hyperbolic path has index zero.** -/
theorem conleyZehnderIndex_hyperbolicPath (x : ℝ) :
    conleyZehnderIndex (hyperbolicPath x) = 0 := by
  -- No matrix on the path has the eigenvalue `-1`, and the signature of `Ψᵀ J - J Ψ` vanishes at
  -- both ends.
  rw [conleyZehnderIndex_eq_signature_sub_of_isUnit_det_add_one _ fun t ↦ ?_,
    ← hyperbolic_zero, coe_hyperbolic, coe_hyperbolic, signature_hypMatrix_transpose_mul_J_sub,
    signature_hypMatrix_transpose_mul_J_sub]
  · simp
  rw [hyperbolicPath_apply, isUnit_iff_ne_zero,
    det_add_one_of_reindex_eq (reindex_coe_hyperbolic _)]
  refine ne_of_gt ?_
  nlinarith [Real.cosh_sq_sub_sinh_sq (x * t), Real.cosh_pos (x * t)]

/-! ### Rotation loops -/

/-- Read on `Fin 2`, the realified rotation path `t ↦ e^(i b t)` is the rotation by `b t`. -/
theorem reindex_coe_map_ofUnitary_diagonalExpPath_apply (b : ℝ) (t : unitInterval) :
    reindex finSumFinEquiv finSumFinEquiv
        ((((diagonalExpPath (Fin 1) b).map continuous_ofUnitary) t : GL (Fin 1 ⊕ Fin 1) ℝ) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      !![Real.cos (b * t), -Real.sin (b * t); Real.sin (b * t), Real.cos (b * t)] := by
  rw [Path.map_coe, Function.comp_apply, coe_ofUnitary, coe_diagonalExpPath_apply]
  set z := cexp ((b * t : ℝ) * I)
  have h : (diagonal fun _ : Fin 1 ↦ z).realify =
      fromBlocks !![z.re] !![-z.im] !![z.im] !![z.re] := by
    ext (i | i) (j | j) <;> simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  rw [h, reindex_fromBlocks_finOne, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- `det (1 - Ψ) = 2 - 2 cos (b t)` for the realified rotation `Ψ = e^(i b t)`. -/
theorem det_one_sub_coe_map_ofUnitary_diagonalExpPath_apply (b : ℝ) (t : unitInterval) :
    (1 - ((((diagonalExpPath (Fin 1) b).map continuous_ofUnitary) t : GL (Fin 1 ⊕ Fin 1) ℝ) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det = 2 - 2 * Real.cos (b * t) := by
  rw [det_one_sub_of_reindex_eq (reindex_coe_map_ofUnitary_diagonalExpPath_apply b t)]
  linear_combination Real.cos_sq_add_sin_sq (b * t)

/-- For even `k`, the realified rotation path `t ↦ e^(i k π t)` is a loop at the identity of
`k / 2` turns. -/
def rotationLoop {k : ℤ} (hk : Even k) : Path (1 : GLSymplectic (Fin 1) ℝ) 1 :=
  ((diagonalExpPath (Fin 1) (k * Real.pi)).map continuous_ofUnitary).cast
    (by simp [← Pi.one_def]) (by
      obtain ⟨j, rfl⟩ := hk
      have h : ((j + j : ℤ) : ℝ) * Real.pi * ((1 : unitInterval) : ℝ) = j * (2 * Real.pi) := by
        push_cast
        ring
      simp only [h, Circle.exp_int_mul_two_pi, ← Pi.one_def, map_one])

theorem rotationLoop_apply {k : ℤ} (hk : Even k) (t : unitInterval) :
    rotationLoop hk t = ((diagonalExpPath (Fin 1) (k * Real.pi)).map continuous_ofUnitary) t :=
  (rfl)

/-- **The rotation loop of `k / 2` turns has index `-k`.** -/
theorem conleyZehnderIndex_rotationLoop {k : ℤ} (hk : Even k) :
    conleyZehnderIndex (rotationLoop hk) = -k := by
  rw [conleyZehnderIndex_congr _ _ (rotationLoop_apply hk),
    conleyZehnderIndex_map_ofUnitary_diagonalExpPath]
  obtain ⟨j, rfl⟩ := hk
  have h : ((j + j : ℤ) : ℝ) * Real.pi / (2 * Real.pi) = j := by
    field_simp
    push_cast
    ring
  simp only [h, Int.floor_intCast, Int.ceil_intCast, Fintype.card_unique, Nat.cast_one]
  push_cast
  ring

end GLSymplectic

end TauCeti
