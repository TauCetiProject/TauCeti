/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.CtrbGramian
public import TauCeti.Analysis.Matrix.Steering
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Exponential.MulVec
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# An explicit steering input from the controllability Gramian

For the system `x' = A x + B u`, the continuous input `u(s) = Bᵀ exp((T - s) Aᵀ) v`
drives the zero state to `W(T) v`, where `W(T)` is the controllability Gramian.
This gives a control joining prescribed endpoints by solving a single linear system.

* `Matrix.steeringMap_gramianInput` evaluates the endpoint map on this family of inputs.
* `Matrix.IsControllable.existsUnique_steer_gramianInput` gives the trajectory for
  the resulting input when the pair is controllable. Uniqueness concerns the trajectory
  for this fixed input.

## References

* E. D. Sontag, *Mathematical Control Theory*, second edition, Theorem 5 and
  formula (3.23), p. 109.
-/

public section

open NormedSpace

namespace Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n]
  (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ)

open scoped Matrix.Norms.Operator in
/-- The linear map sending `v` to the time-reversed output of the transposed system
with initial state `v`, used as an input to the original system. -/
noncomputable def gramianInput : (n → ℝ) →ₗ[ℝ] C(ℝ, m → ℝ) where
  toFun v := ⟨fun s ↦ Bᵀ *ᵥ exp ((T - s) • Aᵀ) *ᵥ v, continuous_const.matrix_mulVec
    (((differentiable_exp_smul_const ℝ Aᵀ).continuous.comp
      (continuous_const.sub continuous_id)).matrix_mulVec continuous_const)⟩
  map_add' v w := by
    refine ContinuousMap.ext fun s ↦ ?_
    simp only [ContinuousMap.coe_mk, mulVec_add, _root_.add_apply]
  map_smul' c v := by
    refine ContinuousMap.ext fun s ↦ ?_
    simp only [ContinuousMap.coe_mk, mulVec_smul, _root_.smul_apply, RingHom.id_apply]

/-- The control at time `s` uses the remaining time `T - s` in the adjoint flow. -/
@[simp] theorem gramianInput_apply (v : n → ℝ) (s : ℝ) :
    gramianInput A B T v s = Bᵀ *ᵥ exp ((T - s) • Aᵀ) *ᵥ v := (rfl)

variable [Fintype m]

open scoped Matrix.Norms.Operator in
/-- From zero, the Gramian input reaches the Gramian applied to its parameter,
even when the Gramian is singular. -/
@[simp] theorem steeringMap_gramianInput (v : n → ℝ) :
    steeringMap A B T (gramianInput A B T v) = ctrbGramian A B T *ᵥ v := by
  let G (s : ℝ) := exp (s • A) * B * Bᵀ * exp (s • Aᵀ)
  have hG : Continuous G :=
    (((differentiable_exp_smul_const ℝ A).continuous.matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul (differentiable_exp_smul_const ℝ Aᵀ).continuous
  have hrev := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
    (fun s ↦ G s *ᵥ v) T
  rw [sub_self, sub_zero] at hrev
  rw [steeringMap_apply]
  simp only [gramianInput_apply, ← mulVecCLM_smul, ← mulVecCLM_exp, mulVecCLM_apply,
    mulVec_mulVec, ← Matrix.mul_assoc]
  refine hrev.trans ?_
  ext i
  -- Project the vector integral onto one coordinate before distributing the finite sum.
  let L : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hc : Continuous fun s ↦ G s *ᵥ v := hG.matrix_mulVec continuous_const
  have hi := L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 T (μ := MeasureTheory.volume))
  simp only [L, ContinuousLinearMap.proj_apply] at hi
  rw [← hi]
  simp only [mulVec, dotProduct, ctrbGramian_apply]
  rw [intervalIntegral.integral_finsetSum (f := fun j s ↦ G s i j * v j)
    (fun j _ ↦ ((hG.matrix_elem i j).mul continuous_const).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_mul_const, G]

variable {A B T}

/-- For a controllable pair, apply the inverse Gramian to the desired displacement from
the free response. The corresponding continuous input gives a unique trajectory with
the prescribed endpoints. -/
theorem IsControllable.existsUnique_steer_gramianInput (h : IsControllable A B)
    (hT : 0 < T) (x₀ x₁ : n → ℝ) :
    let v := (ctrbGramian A B T)⁻¹ *ᵥ (x₁ - exp (T • A) *ᵥ x₀)
    ∃! x : ℝ → n → ℝ, x 0 = x₀ ∧
      (∀ s, HasDerivAt x (A *ᵥ x s + B *ᵥ gramianInput A B T v s) s) ∧ x T = x₁ := by
  intro v
  let u := gramianInput A B T v
  have hf : Continuous fun s ↦ B *ᵥ u s := continuous_const.matrix_mulVec u.continuous
  obtain ⟨x, ⟨hx, hd⟩, huniq⟩ := A.mulVecCLM.existsUnique_hasDerivAt_add hf x₀ 0
  simp only [mulVecCLM_apply] at hd huniq
  refine ⟨x, ⟨hx, hd, ?_⟩, fun y hy ↦ huniq y ⟨hy.1, hy.2.1⟩⟩
  have hW := ((posDef_ctrbGramian_iff A B hT).mpr h).isUnit
  rw [eq_exp_add_steeringMap A B T (gramianInput A B T v) hd, hx,
    steeringMap_gramianInput, ← mulVecCLM_smul, ← mulVecCLM_exp, mulVecCLM_apply]
  dsimp only [v]
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec,
    add_sub_cancel]

end Matrix
