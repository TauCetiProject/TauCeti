/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AuxiliaryOperator.Projection

/-!
# Worked examples: auxiliary operators

* The zero operator has the auxiliary operator `0`, and multiplication by a real number `t` on `ℝ`
  has the auxiliary operator `t / (1 + t ^ 2)`. For `t = 1` its norm is `1 / 2`, so the bound
  `LinearPMap.IsAuxiliaryOperator.norm_le_half` is attained.
* On `ℂ`, as a real Hilbert space, multiplication by `i` is antisymmetric, and with the projection
  `P` onto the real axis `P i P = 0`. The auxiliary operator of `i ∘ P` is `z ↦ im z / 2`
  (`isAuxiliaryOperator_quarterTurn`). The hypotheses of the bounds for `A ∘ P` hold with the
  constant `Λ = 1` of macroscopic coercivity, and `‖B z‖ ≤ ‖z - P z‖ / 2` and
  `Λ / (1 + Λ) ‖P z‖² ≤ ⟪B (A P z), P z⟫` are both equalities.
-/

public section

noncomputable section

open Submodule
open scoped InnerProductSpace

namespace TauCeti.Examples.AuxiliaryOperator

/-- The auxiliary operator of the zero operator is zero. -/
example : (0 : ℝ →ₗ.[ℝ] ℝ).IsAuxiliaryOperator 0 :=
  LinearPMap.isAuxiliaryOperator_def.2 fun _ ↦ ⟨trivial, fun _ ↦ by simp⟩

/-- Multiplication by `t` on `ℝ` has the auxiliary operator `t / (1 + t ^ 2)`. -/
theorem isAuxiliaryOperator_mul (t : ℝ) :
    ((t • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤).IsAuxiliaryOperator
      ((t / (1 + t ^ 2)) • ContinuousLinearMap.id ℝ ℝ) := by
  refine LinearPMap.isAuxiliaryOperator_def.2 fun h ↦ ⟨trivial, fun g ↦ ?_⟩
  have : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [LinearMap.toPMap_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]
  field_simp

/-- For `t = 1` the bound `‖B‖ ≤ 1 / 2` on an auxiliary operator is attained. -/
example : ‖((1 : ℝ) / (1 + 1 ^ 2)) • ContinuousLinearMap.id ℝ ℝ‖ = 1 / 2 := by
  rw [norm_smul, ContinuousLinearMap.norm_id]
  norm_num

/-! ### A quarter turn of the plane -/

/-- Multiplication by `i` on `ℂ`, as an everywhere defined operator on a real Hilbert space. -/
def quarterTurn : ℂ →ₗ.[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ Complex.I).toPMap ⊤

/-- The quarter turn is defined on all of `ℂ`. -/
@[simp]
theorem quarterTurn_domain : quarterTurn.domain = ⊤ :=
  LinearMap.toPMap_domain _ _

/-- The quarter turn sends `z` to `i z`. -/
@[simp]
theorem quarterTurn_apply (z : quarterTurn.domain) : quarterTurn z = Complex.I * z :=
  LinearMap.toPMap_apply _ _ z

/-- The graph of the quarter turn consists of the pairs `(z, i z)`. -/
theorem mem_graph_quarterTurn {z w : ℂ} : (z, w) ∈ quarterTurn.graph ↔ w = Complex.I * z := by
  simp [quarterTurn, LinearPMap.mem_graph_iff, eq_comm]

/-- The quarter turn is antisymmetric. -/
theorem isFormalAdjoint_quarterTurn : quarterTurn.IsFormalAdjoint (-quarterTurn) := by
  intro z w
  rw [LinearPMap.neg_apply, quarterTurn_apply, quarterTurn_apply]
  simp [Complex.inner]
  ring

/-- The orthogonal projection of `ℂ` onto the real axis. -/
theorem starProjection_span_one (z : ℂ) : (ℝ ∙ (1 : ℂ)).starProjection z = z.re := by
  rw [starProjection_unit_singleton ℝ (by simp)]
  simp [Complex.inner]

/-- The operator `z ↦ im z / 2` on `ℂ`. -/
def halfIm : ℂ →L[ℝ] ℂ := (1 / 2 : ℝ) • Complex.ofRealCLM ∘L Complex.imCLM

/-- `halfIm z` is the real number `im z / 2`. -/
@[simp]
theorem halfIm_apply (z : ℂ) : halfIm z = ((z.im / 2 : ℝ) : ℂ) := by
  simp [halfIm]
  ring

/-- The auxiliary operator of `i ∘ P`, for the projection `P` of `ℂ` onto the real axis, is
`z ↦ im z / 2`. -/
theorem isAuxiliaryOperator_quarterTurn :
    (quarterTurn.comap ((ℝ ∙ (1 : ℂ)).starProjection : ℂ →ₗ[ℝ] ℂ)
      LinearMap.id).IsAuxiliaryOperator halfIm := by
  refine LinearPMap.isAuxiliaryOperator_iff.2 fun h ↦ ⟨Complex.I * halfIm h, ?_, fun g z hz ↦ ?_⟩
  · refine (LinearPMap.mem_graph_comap_iff Function.injective_id).2 (mem_graph_quarterTurn.2 ?_)
    simp [starProjection_span_one]
  · have hz' : z = Complex.I * (ℝ ∙ (1 : ℂ)).starProjection g :=
      mem_graph_quarterTurn.1 ((LinearPMap.mem_graph_comap_iff Function.injective_id).1 hz)
    rw [hz']
    simp [starProjection_span_one, Complex.inner, -Complex.ofReal_div]
    ring

/-- `P i P = 0` for the projection `P` onto the real axis. -/
theorem exists_mem_graph_quarterTurn (z : ℂ) :
    ∃ w, ((ℝ ∙ (1 : ℂ)).starProjection z, w) ∈ quarterTurn.graph ∧
      (ℝ ∙ (1 : ℂ)).starProjection w = 0 :=
  ⟨_, mem_graph_quarterTurn.2 rfl, by simp [starProjection_span_one]⟩

/-- For the quarter turn, the bound `‖B z‖ ≤ ‖z - P z‖ / 2` is an equality. -/
example (z : ℂ) :
    ‖halfIm z‖ ≤ ‖z - (ℝ ∙ (1 : ℂ)).starProjection z‖ / 2 ∧
      ‖halfIm z‖ = ‖z - (ℝ ∙ (1 : ℂ)).starProjection z‖ / 2 := by
  refine ⟨isAuxiliaryOperator_quarterTurn.norm_apply_le_norm_sub_starProjection
    isFormalAdjoint_quarterTurn dense_univ (fun z _ ↦ exists_mem_graph_quarterTurn z) z, ?_⟩
  have h : z - z.re = z.im * Complex.I := by
    linear_combination -(Complex.re_add_im z)
  rw [starProjection_span_one, halfIm_apply, h]
  simp

/-- For the quarter turn, `1 - P A² P` is `z ↦ z + re z`, which is onto. -/
theorem dense_quarterTurn : Dense {w : ℂ | ∃ x ∈ (⊤ : Submodule ℝ ℂ), ∃ y z,
    ((ℝ ∙ (1 : ℂ)).starProjection x, y) ∈ quarterTurn.graph ∧ (y, z) ∈ quarterTurn.graph ∧
      w = x - (ℝ ∙ (1 : ℂ)).starProjection z} := by
  refine Dense.mono (fun w _ ↦ ?_) dense_univ
  refine ⟨w - (w.re / 2 : ℝ), trivial, _, _, mem_graph_quarterTurn.2 rfl,
    mem_graph_quarterTurn.2 rfl, ?_⟩
  apply Complex.ext <;> simp [starProjection_span_one]
  ring

/-- For the quarter turn macroscopic coercivity holds with `Λ = 1`, and the lower bound
`Λ / (1 + Λ) ‖P z‖² ≤ ⟪B (A P z), P z⟫` is an equality. -/
example (z : ℂ) :
    let p := (ℝ ∙ (1 : ℂ)).starProjection z
    (1 : ℝ) / (1 + 1) * ‖p‖ ^ 2 ≤ ⟪halfIm (Complex.I * p), p⟫_ℝ ∧
      (1 : ℝ) / (1 + 1) * ‖p‖ ^ 2 = ⟪halfIm (Complex.I * p), p⟫_ℝ := by
  intro p
  refine ⟨isAuxiliaryOperator_quarterTurn.le_re_inner_apply_starProjection
    isFormalAdjoint_quarterTurn dense_quarterTurn zero_le_one (fun x _ y _ hy ↦ ?_)
    (mem_graph_quarterTurn.2 rfl), ?_⟩
  · simp [mem_graph_quarterTurn.1 hy]
  · have hp : p = z.re := starProjection_span_one z
    rw [hp, halfIm_apply, Complex.inner, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.norm_real]
    simp
    ring

end TauCeti.Examples.AuxiliaryOperator
