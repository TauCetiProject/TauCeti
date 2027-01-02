/-
Copyright (c) 2026 AprilCrystal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AprilCrystal
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary
public import TauCeti.Algebra.Lie.Matrix.Single
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.Analysis.Normed.Group.Basic

/-!
# The compact Casimir on the dual of the matrix representation

The contragredient of the adjoint representation acts on the dual of `Matrix n n 𝕜`. This dual is
one slot of the detection tensors `TauCeti.glBlockDetectionSpace`. In matrix-unit coordinates the
action of a matrix unit is adjoint to that of its transpose, and the compact Casimir form is at most
`4 * card n` times the squared norm. This is the bound for each slot in the eigenvalue estimate on
the filtration layers, in `TauCeti.Algebra.Lie.GeneralLinear.Casimir.Detection.Spectrum`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Matrix-unit evaluation identifies the matrix dual with its Euclidean coordinates. -/
noncomputable def glDetectionDualCoordinates :
    Module.Dual 𝕜 (Matrix n n 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 (n × n) :=
  (Matrix.stdBasis 𝕜 n n).dualBasis.equivFun ≪≫ₗ (WithLp.linearEquiv 2 𝕜 ((n × n) → 𝕜)).symm

/-- The coordinate at a pair of indices is evaluation on the corresponding matrix unit. -/
@[simp]
theorem glDetectionDualCoordinates_apply (f : Module.Dual 𝕜 (Matrix n n 𝕜)) (p : n × n) :
    glDetectionDualCoordinates f p = f (Matrix.single p.1 p.2 1) := by
  -- Reading an entry removes the WithLp wrapper on the coefficient function.
  change (Matrix.stdBasis 𝕜 n n).dualBasis.equivFun f p = _
  rw [Module.Basis.dualBasis_equivFun, Matrix.stdBasis_eq_single]

/-- The contragredient of the adjoint representation, in matrix-unit coordinates. -/
noncomputable def glDetectionDualCoordinateAction :
    Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 (EuclideanSpace 𝕜 (n × n)) :=
  glDetectionDualCoordinates.lieConj.toLieHom.comp
    (LieModule.toEnd 𝕜 (Matrix n n 𝕜) (Module.Dual 𝕜 (Matrix n n 𝕜)))

/-- The coordinate action on the coordinates of a functional `f` gives the coordinates of
`⁅A, f⁆`. -/
@[simp]
theorem glDetectionDualCoordinateAction_glDetectionDualCoordinates (A : Matrix n n 𝕜)
    (f : Module.Dual 𝕜 (Matrix n n 𝕜)) :
    glDetectionDualCoordinateAction A (glDetectionDualCoordinates f) =
      glDetectionDualCoordinates ⁅A, f⁆ := by
  simp [glDetectionDualCoordinateAction, LinearEquiv.conj_apply]

/-- A dual matrix unit acts by two coordinate transfers with opposite signs. -/
@[simp]
theorem glDetectionDualCoordinateAction_single_apply (a b i j : n)
    (f : EuclideanSpace 𝕜 (n × n)) :
    glDetectionDualCoordinateAction (Matrix.single a b 1) f (i, j) =
      (if j = a then f (i, b) else 0) - (if i = b then f (a, j) else 0) := by
  obtain ⟨g, rfl⟩ := glDetectionDualCoordinates.surjective f
  simp only [glDetectionDualCoordinateAction_glDetectionDualCoordinates,
    glDetectionDualCoordinates_apply, Module.Dual.lie_apply, Matrix.lie_single_single, mul_one,
    map_sub, neg_sub, apply_ite g, map_zero, eq_comm (a := b) (b := i)]

/-- In the Hilbert coordinates, each dual matrix unit is adjoint to its transpose. -/
theorem inner_glDetectionDualCoordinateAction_single (a b : n)
    (f g : EuclideanSpace 𝕜 (n × n)) :
    ⟪glDetectionDualCoordinateAction (Matrix.single a b 1) f, g⟫_𝕜 =
      ⟪f, glDetectionDualCoordinateAction (Matrix.single b a 1) g⟫_𝕜 := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type,
    glDetectionDualCoordinateAction_single_apply, RCLike.inner_apply]
  simp only [map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [apply_ite (starRingEnd 𝕜), map_zero, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp
  · simp only [apply_ite (starRingEnd 𝕜), map_zero, ite_mul, mul_ite, zero_mul, mul_zero]
    simp

/-- The coordinate action satisfies signature adjointness on equal-sign matrix units. -/
theorem isSignatureAdjointOn_glDetectionDualCoordinateAction (ε : n → Bool) :
    IsSignatureAdjointOn (𝕜 := 𝕜) glDetectionDualCoordinateAction ε (fun a b ↦ ε a = ε b) := by
  rw [isSignatureAdjointOn_iff]
  intro a b hab f g
  simpa only [ite_eq_left hab, one_mul] using inner_glDetectionDualCoordinateAction_single a b f g

/-- The dual slot's block Casimir quadratic form is at most
`4 * Fintype.card n` times its squared Hilbert norm. -/
theorem re_inner_glBlockCasimir_glDetectionDualCoordinateAction_le (ε : n → Bool)
    (f : EuclideanSpace 𝕜 (n × n)) :
    RCLike.re ⟪f, glBlockCasimir glDetectionDualCoordinateAction ε f⟫_𝕜 ≤
      4 * (Fintype.card n : ℝ) * ‖f‖ ^ 2 := by
  rw [re_inner_glBlockCasimir (isSignatureAdjointOn_glDetectionDualCoordinateAction ε)]
  calc
    _ ≤ ∑ a : n, ∑ b : n, ‖glDetectionDualCoordinateAction (Matrix.single b a 1) f‖ ^ 2 :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ a : n, ∑ b : n, ∑ i : n, ∑ j : n,
        2 * (‖if j = b then f (i, a) else 0‖ ^ 2 + ‖if i = a then f (b, j) else 0‖ ^ 2) := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        glDetectionDualCoordinateAction_single_apply]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        simpa using norm_sub_sq_le_two_mul _ _ (0 : 𝕜)
    _ = _ := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_add,
        Finset.sum_add_distrib, ← Finset.mul_sum, apply_ite Norm.norm, norm_zero,
        apply_ite (fun x : ℝ ↦ x ^ 2), zero_pow (by decide : 2 ≠ 0)]
      have hcol (a b : n) : (∑ i : n, ∑ j : n, if j = b then ‖f (i, a)‖ ^ 2 else 0) =
          ∑ i : n, ‖f (i, a)‖ ^ 2 := by simp
      have hrow (a b : n) : (∑ i : n, ∑ j : n, if i = a then ‖f (b, j)‖ ^ 2 else 0) =
          ∑ j : n, ‖f (b, j)‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp
      simp only [hcol, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun a i ↦ ‖f (i, a)‖ ^ 2)]
      ring

end TauCeti
