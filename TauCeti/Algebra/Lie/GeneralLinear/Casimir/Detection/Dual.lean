/-
Copyright (c) 2026 AprilCrystal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AprilCrystal
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Detection.Tensor
public import TauCeti.Algebra.Lie.Matrix.Single
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The compact Casimir on a detection dual factor

The ordinary adjoint representation induces a contragredient action on the matrix
dual. Matrix-unit evaluations give the Hilbert coordinates on that same dual.
In these coordinates the block Casimir form is bounded above by four times the
matrix index cardinality. -/

public section

open scoped InnerProductSpace

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The contragredient of the adjoint representation on the matrix dual
used in the detection tensor. -/
def glDetectionDualAction :
    Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ (ULift.{v} (Matrix n n ℂ))) := by
  let adjoint := (ULift.moduleEquiv (R := ℂ) (M := Matrix n n ℂ)).symm.lieConj.toLieHom.comp
    (LieModule.toEnd ℂ (Matrix n n ℂ) (Matrix n n ℂ))
  let _ := LieRingModule.compLieHom (ULift.{v} (Matrix n n ℂ)) adjoint
  let _ := LieModule.compLieHom (ULift.{v} (Matrix n n ℂ)) adjoint
  exact LieModule.toEnd ℂ (Matrix n n ℂ) (Module.Dual ℂ (ULift.{v} (Matrix n n ℂ)))

/-- The action on the dual evaluates by precomposing with the negative matrix bracket. -/
@[simp]
theorem glDetectionDualAction_apply (A : Matrix n n ℂ)
    (f : Module.Dual ℂ (ULift.{v} (Matrix n n ℂ))) (X : Matrix n n ℂ) :
    glDetectionDualAction A f ⟨X⟩ = -f ⟨⁅A, X⁆⟩ := by
  unfold glDetectionDualAction
  rfl

/-- Evaluation on matrix units identifies the dual factor with its Euclidean
coordinate space. -/
noncomputable def glDetectionDualCoordinates :
    Module.Dual ℂ (ULift.{v} (Matrix n n ℂ)) ≃ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
  ((Matrix.stdBasis ℂ n n).map ULift.moduleEquiv.symm).dualBasis.equivFun ≪≫ₗ
    (WithLp.linearEquiv 2 ℂ ((n × n) → ℂ)).symm

/-- The coordinate at a pair of indices is evaluation on the corresponding matrix unit. -/
@[simp]
theorem glDetectionDualCoordinates_apply (f : Module.Dual ℂ (ULift.{v} (Matrix n n ℂ)))
    (p : n × n) :
    glDetectionDualCoordinates f p = f ⟨Matrix.single p.1 p.2 1⟩ := by
  change ((Matrix.stdBasis ℂ n n).map ULift.moduleEquiv.symm).dualBasis.equivFun f p = _
  rw [Module.Basis.dualBasis_equivFun, Module.Basis.map_apply, Matrix.stdBasis_eq_single]
  rfl

/-- The dual action transported to matrix-unit coordinates. -/
noncomputable def glDetectionDualCoordinateAction :
    Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (EuclideanSpace ℂ (n × n)) :=
  (glDetectionDualCoordinates.{u, 0} (n := n)).lieConj.toLieHom.comp glDetectionDualAction

/-- A dual matrix unit acts by two coordinate transfers with opposite signs. -/
theorem glDetectionDualCoordinateAction_single_apply (a b i j : n)
    (f : EuclideanSpace ℂ (n × n)) :
    glDetectionDualCoordinateAction (Matrix.single a b 1) f (i, j) =
      (if j = a then f (i, b) else 0) - (if i = b then f (a, j) else 0) := by
  let g := (glDetectionDualCoordinates.{u, 0} (n := n)).symm f
  change glDetectionDualCoordinates (glDetectionDualAction (Matrix.single a b 1) g) (i, j) = _
  have hg (p : n × n) : g ⟨Matrix.single p.1 p.2 1⟩ = f p := by
    rw [← glDetectionDualCoordinates_apply, LinearEquiv.apply_symm_apply]
  rw [glDetectionDualCoordinates_apply, glDetectionDualAction_apply, Matrix.lie_single_single]
  let eval : Matrix n n ℂ →ₗ[ℂ] ℂ := g.comp ULift.moduleEquiv.symm.toLinearMap
  change -eval ((if b = i then Matrix.single a j (1 * 1) else 0) -
    if j = a then Matrix.single i b (1 * 1) else 0) = _
  have heval (p : n × n) : eval (Matrix.single p.1 p.2 1) = f p := hg p
  simp only [mul_one, map_sub, neg_sub, apply_ite eval, map_zero,
    heval (i, b), heval (a, j), eq_comm (a := b) (b := i)]

/-- The Hilbert-coordinate action agrees with the action for any universe lift
of the matrix factor. -/
theorem glDetectionDualCoordinates_action (A : Matrix n n ℂ)
    (f : Module.Dual ℂ (ULift.{v} (Matrix n n ℂ))) :
    glDetectionDualCoordinates (glDetectionDualAction A f) =
      glDetectionDualCoordinateAction A (glDetectionDualCoordinates f) := by
  let g := (glDetectionDualCoordinates.{u, 0} (n := n)).symm (glDetectionDualCoordinates f)
  have h (X : Matrix n n ℂ) : g ⟨X⟩ = f ⟨X⟩ := by
    let b := Matrix.stdBasis ℂ n n
    let ev₀ : Matrix n n ℂ →ₗ[ℂ] ℂ := g.comp ULift.moduleEquiv.symm.toLinearMap
    let ev : Matrix n n ℂ →ₗ[ℂ] ℂ := f.comp ULift.moduleEquiv.symm.toLinearMap
    change ev₀ X = ev X
    congr 1
    apply b.ext
    intro p
    change g ⟨(Matrix.stdBasis ℂ n n) p⟩ = f ⟨(Matrix.stdBasis ℂ n n) p⟩
    rw [Matrix.stdBasis_eq_single, ← glDetectionDualCoordinates_apply g p,
      ← glDetectionDualCoordinates_apply f p]
    exact congrArg (fun z : EuclideanSpace ℂ (n × n) ↦ z p)
      ((glDetectionDualCoordinates.{u, 0} (n := n)).apply_symm_apply (glDetectionDualCoordinates f))
  ext p
  change glDetectionDualCoordinates (glDetectionDualAction A f) p =
    glDetectionDualCoordinates (glDetectionDualAction A g) p
  simp only [glDetectionDualCoordinates_apply, glDetectionDualAction_apply, h]

/-- Transporting the block Casimir to matrix-unit Hilbert coordinates. -/
theorem glDetectionDualCoordinates_glBlockCasimir (ε : n → Bool)
    (f : Module.Dual ℂ (ULift.{v} (Matrix n n ℂ))) :
    glDetectionDualCoordinates (glBlockCasimir glDetectionDualAction ε f) =
      glBlockCasimir glDetectionDualCoordinateAction ε (glDetectionDualCoordinates f) := by
  simp only [glBlockCasimir_def, glRelationCasimir_apply, map_sum,
    glDetectionDualCoordinates_action]

/-- In the Hilbert coordinates, each dual matrix unit is adjoint to its transpose. -/
theorem inner_glDetectionDualCoordinateAction_single (a b : n)
    (f g : EuclideanSpace ℂ (n × n)) :
    ⟪glDetectionDualCoordinateAction (Matrix.single a b 1) f, g⟫_ℂ =
      ⟪f, glDetectionDualCoordinateAction (Matrix.single b a 1) g⟫_ℂ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type,
    glDetectionDualCoordinateAction_single_apply, RCLike.inner_apply]
  simp only [map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [apply_ite (starRingEnd ℂ), map_zero, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp
  · simp only [apply_ite (starRingEnd ℂ), map_zero, ite_mul, mul_ite, zero_mul, mul_zero]
    simp

private theorem glDetectionDualCoordinateAction_isSignatureAdjointOn (ε : n → Bool) :
    IsSignatureAdjointOn glDetectionDualCoordinateAction ε (fun a b ↦ ε a = ε b) := by
  rw [isSignatureAdjointOn_iff]
  intro a b hab f g
  simpa only [ite_eq_left hab, one_mul] using inner_glDetectionDualCoordinateAction_single a b f g

private theorem norm_sub_sq_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  calc
    ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _ ≤ _ := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- The dual slot's block Casimir quadratic form is at most
`4 * Fintype.card n` times its squared Hilbert norm. -/
private theorem re_inner_glBlockCasimir_detectionDual_le (ε : n → Bool)
    (f : EuclideanSpace ℂ (n × n)) :
    (⟪f, glBlockCasimir glDetectionDualCoordinateAction ε f⟫_ℂ).re ≤
      4 * (Fintype.card n : ℝ) * ‖f‖ ^ 2 := by
  change RCLike.re (⟪f, glBlockCasimir glDetectionDualCoordinateAction ε f⟫_ℂ) ≤ _
  rw [glBlockCasimir_def,
    inner_glRelationCasimir (glDetectionDualCoordinateAction_isSignatureAdjointOn ε),
    RCLike.ofReal_re]
  calc
    _ ≤ ∑ a : n, ∑ b : n, ‖glDetectionDualCoordinateAction (Matrix.single b a 1) f‖ ^ 2 := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      calc
        _ = ∑ b ∈ Finset.univ.filter (fun b ↦ ε a = ε b),
            ‖glDetectionDualCoordinateAction (Matrix.single b a 1) f‖ ^ 2 := by
          exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_filter.mp hb).2]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          sq_nonneg _
    _ ≤ ∑ a : n, ∑ b : n, ∑ i : n, ∑ j : n,
        2 * (‖if j = b then f (i, a) else 0‖ ^ 2 + ‖if i = a then f (b, j) else 0‖ ^ 2) := by
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        glDetectionDualCoordinateAction_single_apply]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_sub_sq_le _ _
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

/-- The lifted algebraic dual has compact Casimir form bounded by four times the matrix size
times its squared norm in matrix-unit coordinates. -/
theorem re_inner_glBlockCasimir_detectionDualFactor_le (ε : n → Bool)
    (f : Module.Dual ℂ (ULift.{v} (Matrix n n ℂ))) :
    (⟪glDetectionDualCoordinates f,
      glDetectionDualCoordinates (glBlockCasimir glDetectionDualAction ε f)⟫_ℂ).re ≤
      4 * (Fintype.card n : ℝ) * ‖glDetectionDualCoordinates f‖ ^ 2 := by
  rw [glDetectionDualCoordinates_glBlockCasimir]
  exact re_inner_glBlockCasimir_detectionDual_le ε _

end TauCeti
