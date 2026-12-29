/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Hypocoercivity
public import TauCeti.Examples.Analysis.InnerProductSpace.LinearPMap.AuxiliaryOperator
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Worked example: the damped oscillator

The equations `x' = y`, `y' = -x - y` of an oscillator with friction read `z' = L z` for
`z = x + i y` and `L z = -i im z - i z`. The friction `S z = -i im z` acts only on the velocity
`im z`, and the rotation `A z = i z` exchanges position and velocity. So `⟪L z, z⟫ = -(im z) ^ 2`
vanishes on the real axis, and `L` is not strictly dissipative in the given norm.

The hypocoercivity theorem applies, with `P` the projection onto the real axis, `Λm = ΛM = 1`,
`c₁ = 1 / 2` and `c₂ = 0`. The admissible weight is `2 / 15`, and the theorem gives
`‖exp (t L)‖ ≤ √(17 / 13) * exp (-t / 34)`. The rate is far from optimal: the eigenvalues of `L`
have real part `-1 / 2`.
-/

public section

noncomputable section

open Submodule TauCeti.Semigroups TauCeti.Examples.AuxiliaryOperator
open LinearPMap.HypocoercivityHypotheses (admissibleWeight admissibleWeight_def)
open scoped InnerProductSpace

namespace TauCeti.Examples.DampedOscillator

/-- The friction `z ↦ -i im z`. -/
def friction : ℂ →L[ℝ] ℂ := -(Complex.imCLM.smulRight Complex.I)

/-- The friction sends `z` to `-i im z`. -/
@[simp]
theorem friction_apply (z : ℂ) : friction z = -(z.im * Complex.I) := by
  simp [friction]

/-- The generator `z ↦ -i im z - i z` of the damped oscillator. -/
def oscillator : ℂ →L[ℝ] ℂ := friction - ContinuousLinearMap.mul ℝ ℂ Complex.I

/-- The generator of the damped oscillator sends `z` to `-i im z - i z`. -/
@[simp]
theorem oscillator_apply (z : ℂ) : oscillator z = -(z.im * Complex.I) - Complex.I * z := by
  simp [oscillator]

/-- The generator of the damped oscillator is not strictly dissipative: `⟪L 1, 1⟫ = 0`. -/
example : ⟪oscillator 1, 1⟫_ℝ = 0 := by
  simp [Complex.inner]

/-- The damped oscillator satisfies the hypotheses of the hypocoercivity theorem, for the projection
onto the real axis and the constants `Λm = ΛM = 1`, `c₁ = 1 / 2`, `c₂ = 0`. -/
theorem hypocoercivityHypotheses_oscillator :
    ((oscillator : ℂ →ₗ[ℝ] ℂ).toPMap ⊤).HypocoercivityHypotheses
      ((friction : ℂ →ₗ[ℝ] ℂ).toPMap ⊤) quarterTurn (ℝ ∙ (1 : ℂ)) ⊤ halfIm 1 1 (1 / 2) 0 := by
  have hS {z w : ℂ} : (z, w) ∈ ((friction : ℂ →ₗ[ℝ] ℂ).toPMap ⊤).graph ↔ w = friction z := by
    simp [LinearPMap.mem_graph_iff, eq_comm]
  have hsub (z : ℂ) : z - z.re = z.im * Complex.I := by
    linear_combination -(Complex.re_add_im z)
  exact
    { hasCore := LinearPMap.hasCore_toPMap_top_of_dense oscillator dense_univ
      le_domain_sym := le_rfl
      le_domain_anti := quarterTurn_domain.ge
      sub_mem_graph := fun x _ y z hy hz ↦ by
        rw [hS.1 hy, mem_graph_quarterTurn.1 hz]
        simp [LinearPMap.mem_graph_iff]
      isFormalAdjoint_sym := fun z w ↦ by
        simp [Complex.inner]
      isFormalAdjoint_anti := isFormalAdjoint_quarterTurn
      sym_eq_zero := fun x hx ↦ by
        obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx
        exact hS.2 (by simp)
      exists_starProjection_eq_zero := fun z _ ↦ exists_mem_graph_quarterTurn z
      microscopic := fun x _ y hy ↦ by
        rw [hS.1 hy, starProjection_span_one, hsub]
        simp [Complex.inner, ← sq]
      macroscopic := fun x _ y _ hy ↦ by
        simp [mem_graph_quarterTurn.1 hy]
      dense_sub_starProjection := dense_quarterTurn
      isAuxiliaryOperator := isAuxiliaryOperator_quarterTurn
      norm_apply_sym_le := fun x _ y hy ↦ by
        rw [hS.1 hy, starProjection_span_one, hsub, halfIm_apply, Complex.norm_real]
        simp
        linarith
      norm_apply_anti_le := fun x _ y z hy hz ↦ by
        rw [mem_graph_quarterTurn.1 hy, mem_graph_quarterTurn.1 hz, starProjection_span_one,
          ← mul_sub, hsub]
        simp }

/-- For `Λm = ΛM = 1` and vanishing auxiliary bounds the admissible weight is `1 / 4`. -/
example : admissibleWeight 1 1 0 = 1 / 4 := by
  norm_num [admissibleWeight_def]

/-- The admissible weight of the damped oscillator is `2 / 15`. -/
theorem admissibleWeight_oscillator : admissibleWeight 1 1 (1 / 2 + 0) = 2 / 15 := by
  norm_num [admissibleWeight_def]

/-- **Exponential decay of the damped oscillator**, in the form given by the hypocoercivity theorem:
`‖exp (t L)‖ ≤ √(17 / 13) * exp (-t / 34)` for `t ≥ 0`. -/
theorem hasGrowthBound_oscillator :
    (StronglyContinuousSemigroup.ofBounded oscillator).HasGrowthBound (-(1 / 34)) √(17 / 13) := by
  have hyp := hypocoercivityHypotheses_oscillator
  rw [← StronglyContinuousSemigroup.ofBounded_generator] at hyp
  have h := hyp.hasGrowthBound one_pos (ε := 2 / 15) (by norm_num)
    admissibleWeight_oscillator.ge (by norm_num)
  convert h using 2 <;> norm_num

/-- A strictly dissipative generator, `⟪L x, x⟫ ≤ -λ ‖x‖ ^ 2`, gives the growth bound `(-λ, 1)`: the
Lyapunov lemma with the quadratic form `‖x‖ ^ 2`. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : StronglyContinuousSemigroup H) {lam : ℝ}
    (h : ∀ x : T.generator.domain, ⟪T.generator x, (x : H)⟫_ℝ ≤ -lam * ‖(x : H)‖ ^ 2) :
    T.HasGrowthBound (-lam) 1 := by
  simpa using T.hasGrowthBound_of_form_dissipation (M := .id ℝ H) (lam := lam) one_pos le_rfl
    (by simp) (by simp) fun x ↦ by
      have := h x
      simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
        real_inner_comm (T.generator x) (x : H)]
      linarith

end TauCeti.Examples.DampedOscillator
