/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order
import TauCeti.Algebra.BigOperators.Finset.SumComm
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Coordinate changes of the Hamilton block

A linear change of frame acts twice on the ordered-pair coordinates and once on
vector coordinates. Its congruence action transports Hamilton's block, without
requiring the coordinate map to be invertible. The corresponding infinitesimal
action differentiates each tensor slot.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.RicciFlow.Harnack

variable {I J K : Type*}

/-- Coordinate transformation on ordered pairs and vectors induced by a frame change. -/
def hamiltonFrameChange (C : Matrix J I ℝ) : Matrix ((J × J) ⊕ J) ((I × I) ⊕ I) ℝ :=
  fromBlocks (C ⊗ₖ C) 0 0 C

/-- The frame change is block diagonal, with the tensor-square action on ordered pairs. -/
theorem hamiltonFrameChange_def (C : Matrix J I ℝ) :
    hamiltonFrameChange C = fromBlocks (C ⊗ₖ C) 0 0 C := by rw [hamiltonFrameChange]

/-- Induced coordinate transformations compose as the underlying matrices do. -/
theorem hamiltonFrameChange_mul [Fintype I] (C : Matrix J I ℝ) (D : Matrix I K ℝ) :
    hamiltonFrameChange (C * D) = hamiltonFrameChange C * hamiltonFrameChange D := by
  simp only [hamiltonFrameChange_def, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, mul_kronecker_mul]

/-- The induced action of the identity frame change is the identity. -/
@[simp]
theorem hamiltonFrameChange_one [DecidableEq I] :
    hamiltonFrameChange (1 : Matrix I I ℝ) = 1 := by
  rw [hamiltonFrameChange_def, one_kronecker_one, fromBlocks_one]

/-- Transposing the frame change transposes its induced transformation. -/
theorem hamiltonFrameChange_transpose (C : Matrix J I ℝ) :
    hamiltonFrameChange Cᵀ = (hamiltonFrameChange C)ᵀ := by
  rw [hamiltonFrameChange_def, hamiltonFrameChange_def, fromBlocks_transpose, transpose_zero,
    transpose_zero, kroneckerMap_transpose]

variable [Fintype I]

/-- A simultaneous covariant coordinate change on the three Hamilton tensors gives the
congruence of their combined block. -/
theorem hamiltonBlock_eq_hamiltonFrameChange_mul_mul_transpose
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (C : Matrix J I ℝ) :
    hamiltonBlock
      (fun a b c d ↦ ∑ i, ∑ j, ∑ k, ∑ l, C a i * C b j * R i j k l * C c k * C d l)
      (fun a b c ↦ ∑ i, ∑ j, ∑ k, C a i * C b j * P i j k * C c k)
      (fun a b ↦ ∑ i, ∑ j, C a i * M i j * C b j) =
      hamiltonFrameChange C * hamiltonBlock R P M * (hamiltonFrameChange C)ᵀ := by
  simp only [hamiltonFrameChange_def, hamiltonBlock_def, fromBlocks_transpose,
    transpose_zero, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  ext (ab | a) (cd | c)
  · simp only [fromBlocks_apply₁₁, Matrix.mul_apply,
      Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [fromBlocks_apply₁₂, Matrix.mul_apply,
      Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
  · simp only [fromBlocks_apply₂₁, Matrix.mul_apply,
      Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply, Matrix.of_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · simp only [fromBlocks_apply₂₂, Matrix.mul_apply,
      transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]

/-- Congruence by the induced frame change preserves positive semidefiniteness. -/
theorem _root_.Matrix.PosSemidef.hamiltonFrameChange_mul_mul_transpose
    {A : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ} (hA : A.PosSemidef)
    (C : Matrix J I ℝ) : (hamiltonFrameChange C * A * (hamiltonFrameChange C)ᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hA.mul_mul_conjTranspose_same (hamiltonFrameChange C)

/-- Positive semidefiniteness is preserved under a simultaneous coordinate substitution;
the coordinate transformation need not be invertible. -/
theorem hamiltonBlock_frameChange_posSemidef_of_posSemidef
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (C : Matrix J I ℝ) (hQ : (hamiltonBlock R P M).PosSemidef) :
    (hamiltonBlock
      (fun a b c d ↦ ∑ i, ∑ j, ∑ k, ∑ l, C a i * C b j * R i j k l * C c k * C d l)
      (fun a b c ↦ ∑ i, ∑ j, ∑ k, C a i * C b j * P i j k * C c k)
      (fun a b ↦ ∑ i, ∑ j, C a i * M i j * C b j)).PosSemidef := by
  rw [hamiltonBlock_eq_hamiltonFrameChange_mul_mul_transpose]
  exact hQ.hamiltonFrameChange_mul_mul_transpose C

variable [DecidableEq I]

/-- The infinitesimal frame action on ordered pairs and vectors is the sum of the actions
on their individual coordinate slots. -/
def hamiltonFrameAction (C : Matrix I I ℝ) : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ :=
  fromBlocks (C ⊗ₖ 1 + 1 ⊗ₖ C) 0 0 C

omit [Fintype I] in
/-- The infinitesimal frame action is block diagonal. -/
theorem hamiltonFrameAction_def (C : Matrix I I ℝ) :
    hamiltonFrameAction C = fromBlocks (C ⊗ₖ 1 + 1 ⊗ₖ C) 0 0 C := by
  rw [hamiltonFrameAction]

/-- The infinitesimal frame action on the Hamilton block differentiates each covariant
tensor slot. -/
theorem hamiltonBlock_frameAction
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (C : Matrix I I ℝ) :
    hamiltonFrameAction C * hamiltonBlock R P M +
      hamiltonBlock R P M * (hamiltonFrameAction C)ᵀ =
    hamiltonBlock
      (fun a b c d ↦ ∑ e, (C a e * R e b c d + C b e * R a e c d +
        C c e * R a b e d + C d e * R a b c e))
      (fun a b c ↦ ∑ e, (C a e * P e b c + C b e * P a e c + C c e * P a b e))
      (fun a b ↦ ∑ e, (C a e * M e b + C b e * M a e)) := by
  simp only [hamiltonFrameAction_def, hamiltonBlock_def, fromBlocks_transpose, transpose_zero,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_add]
  ext (ac | a) (bd | b) <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, transpose_apply, Matrix.of_apply, mul_add, add_mul,
      ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  all_goals
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq I] in
/-- Simultaneous infinitesimal frame action on all covariant slots contributes zero in a
null direction of a positive semidefinite Hamilton block. -/
theorem hamiltonBlockQuadratic_frameAction_eq_zero_of_quadratic_eq_zero
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M U C : I → I → ℝ) (W : I → ℝ)
    (hQ : (hamiltonBlock R P M).PosSemidef) (hnull : hamiltonBlockQuadratic R P M U W = 0) :
    hamiltonBlockQuadratic
      (fun a b c d ↦ ∑ e, (C a e * R e b c d + C b e * R a e c d +
        C c e * R a b e d + C d e * R a b c e))
      (fun a b c ↦ ∑ e, (C a e * P e b c + C b e * P a e c + C c e * P a b e))
      (fun a b ↦ ∑ e, (C a e * M e b + C b e * M a e)) U W = 0 := by
  classical
  let z : ((I × I) ⊕ I) → ℝ := Sum.elim (fun ac ↦ U ac.1 ac.2) W
  have hz : z ⬝ᵥ (hamiltonBlock R P M *ᵥ z) = 0 :=
    (hamiltonBlock_quadratic_eq R P M U W).trans hnull
  have h := hQ.dotProduct_add_mul_conjTranspose_mulVec_eq_zero z
    (by simpa only [star_trivial] using hz) (hamiltonFrameAction C)
  rw [star_trivial, conjTranspose_eq_transpose_of_trivial] at h
  rw [hamiltonBlock_frameAction R P M C] at h
  simpa only [z, hamiltonBlock_quadratic_eq] using h

end TauCeti.RicciFlow.Harnack
