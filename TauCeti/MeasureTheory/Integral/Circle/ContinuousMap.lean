/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.MeasureTheory.Integral.Circle.Integral
import TauCeti.Topology.ContinuousOn.Extension

/-! # Circle integration on continuous boundary functions

`TauCeti.circleIntegralCLM` integrates a continuous function on the circle, viewed as a
subtype of `ℂ`. Its operator norm is at most the circumference `2 * π * |R|`, with equality
for every nontrivial complete codomain. Continuity lets us integrate uniformly convergent
series term by term using only their boundary values.

For complete spaces, `ContinuousLinearMap.map_circleIntegralCLM` moves a continuous complex
linear map inside the integral. `ContinuousLinearMap.comp_circleIntegralCLM` gives the same
identity as an equality of operators.

The radius may be negative or zero, as for Mathlib's `circleIntegral`.
-/

public section

open Complex MeasureTheory Metric Set
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace TauCeti

private theorem intervalIntegrable_boundary (c : ℂ) (R : ℝ)
    (f : C(sphere c |R|, E)) :
    IntervalIntegrable (fun θ => deriv (circleMap c R) θ •
      f ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩) volume 0 (2 * π) := by
  apply Continuous.intervalIntegrable
  simp only [deriv_circleMap]
  fun_prop

/-- Circle integration as a continuous complex linear map on continuous boundary functions.
For an incomplete codomain, this is the zero map, as Mathlib defines its integral to be zero. -/
noncomputable def circleIntegralCLM (c : ℂ) (R : ℝ) : C(sphere c |R|, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ θ in 0..2 * π, deriv (circleMap c R) θ •
        f ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩
      map_add' := fun f g => by
        simp only [add_apply, smul_add]
        exact intervalIntegral.integral_add (intervalIntegrable_boundary c R f)
          (intervalIntegrable_boundary c R g)
      map_smul' := fun a f => by
        simp only [smul_apply, RingHom.id_apply, smul_comm _ a]
        exact intervalIntegral.integral_smul a _ }
    (2 * π * |R|) fun f => by
      calc
        _ ≤ |R| * ‖f‖ * |2 * π - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
            simp only [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero,
              norm_I, mul_one]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg R)
        _ = _ := by rw [sub_zero, abs_of_pos Real.two_pi_pos]; ring

/-- The boundary integral is the usual integral in the angular parametrization. -/
theorem circleIntegralCLM_apply (c : ℂ) (R : ℝ) (f : C(sphere c |R|, E)) :
    circleIntegralCLM c R f = ∫ θ in 0..2 * π, deriv (circleMap c R) θ •
      f ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩ := (rfl)

/-- Any ambient function agreeing with the boundary data has the same circle integral. -/
theorem circleIntegralCLM_eq_circleIntegral (c : ℂ) (R : ℝ)
    (f : C(sphere c |R|, E)) (g : ℂ → E) (hg : ∀ z, f z = g z) :
    circleIntegralCLM c R f = ∮ z in C(c, R), g z := by
  simp only [circleIntegralCLM_apply, hg, circleIntegral]

/-- The operator norm of circle integration is at most the circumference. -/
theorem norm_circleIntegralCLM_le (c : ℂ) (R : ℝ) :
    ‖circleIntegralCLM (E := E) c R‖ ≤ 2 * π * |R| := by
  apply LinearMap.mkContinuous_norm_le
  positivity

/-- For a nontrivial complete codomain, the operator norm of circle integration equals the
circumference `2 * π * |R|`. For `R ≠ 0`, the boundary function `z ↦ (z - c)⁻¹ • v` with
`‖v‖ = |R|` has norm one and attains the bound. -/
@[simp]
theorem norm_circleIntegralCLM [CompleteSpace E] [Nontrivial E] (c : ℂ) (R : ℝ) :
    ‖circleIntegralCLM (E := E) c R‖ = 2 * π * |R| := by
  refine le_antisymm (norm_circleIntegralCLM_le c R) ?_
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  -- The reciprocal kernel cancels the angular factor in the tangent vector.
  obtain ⟨v, hv⟩ := exists_norm_eq E (abs_nonneg R)
  have hne : ∀ z : sphere c |R|, (z : ℂ) - c ≠ 0 := fun z =>
    sub_ne_zero.2 (ne_of_mem_sphere z.property (abs_ne_zero.2 hR))
  let f : C(sphere c |R|, E) :=
    ⟨fun z => ((z : ℂ) - c)⁻¹ • v, by fun_prop (disch := exact hne)⟩
  have hf : ‖f‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun z => ?_
    simp [f, norm_smul, mem_sphere_iff_norm.1 z.property, hv, inv_mul_cancel₀ (abs_ne_zero.2 hR)]
  have hval : circleIntegralCLM c R f = (2 * π * I) • v := by
    rw [circleIntegralCLM_eq_circleIntegral c R f (fun z => (z - c)⁻¹ • v) (fun _ => rfl),
      circleIntegral.integral_smul_const, circleIntegral.integral_sub_center_inv c hR]
  simpa [hval, norm_smul, hv, abs_of_pos Real.pi_pos] using
    (circleIntegralCLM c R).unit_le_opNorm f hf

/-- Circle integration on a circle of radius zero is the zero operator. -/
@[simp]
theorem circleIntegralCLM_zero_radius (c : ℂ) : circleIntegralCLM (E := E) c 0 = 0 :=
  norm_le_zero_iff.1 (by simpa using norm_circleIntegralCLM_le (E := E) c 0)

/-- For an incomplete codomain, circle integration is the zero operator. -/
theorem circleIntegralCLM_of_not_completeSpace (hE : ¬CompleteSpace E) (c : ℂ) (R : ℝ) :
    circleIntegralCLM (E := E) c R = 0 := by
  ext f
  obtain ⟨g, _, hg⟩ := f.continuous.exists_continuousOn_eq
  simp [circleIntegralCLM_eq_circleIntegral c R f g (fun z => (hg z).symm),
    circleIntegral.integral_of_not_completeSpace hE]

/-- Circle integration of a constant boundary function vanishes. -/
@[simp]
theorem circleIntegralCLM_const (c : ℂ) (R : ℝ) (y : E) :
    circleIntegralCLM c R (ContinuousMap.const _ y) = 0 := by
  by_cases hE : CompleteSpace E
  · rw [circleIntegralCLM_eq_circleIntegral c R _ (fun _ => (1 : ℂ) • y) (fun _ => by simp),
      circleIntegral.integral_smul_const]
    simpa using congrArg (· • y)
      (circleIntegral.integral_sub_zpow_of_ne (n := 0) (by decide) c c R)
  · simp [circleIntegralCLM_of_not_completeSpace hE]

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

/-- A continuous complex linear map between complete spaces can be applied before or after
integrating a continuous boundary function. -/
theorem map_circleIntegralCLM (L : E →L[ℂ] F) (c : ℂ) (R : ℝ) (f : C(sphere c |R|, E)) :
    L (circleIntegralCLM c R f) = circleIntegralCLM c R (L.toContinuousMap.comp f) := by
  obtain ⟨g, hcont, hg⟩ := f.continuous.exists_continuousOn_eq
  rw [circleIntegralCLM_eq_circleIntegral c R f g (fun z => (hg z).symm),
    ← L.circleIntegral_comp_comm hcont.circleIntegrable']
  exact (circleIntegralCLM_eq_circleIntegral c R _ (L ∘ g) (fun z => by simp [hg])).symm

/-- Circle integration commutes with postcomposition by a continuous complex linear map
between complete spaces. -/
theorem comp_circleIntegralCLM (L : E →L[ℂ] F) (c : ℂ) (R : ℝ) :
    L.comp (circleIntegralCLM c R) =
      (circleIntegralCLM c R).comp (L.compLeftContinuous ℂ (sphere c |R|)) := by
  ext f : 1
  have hcomp := (compLeftContinuous_apply ℂ _ L f).trans
    (AddMonoidHom.compLeftContinuous_apply _ L.toLinearMap.toAddMonoidHom L.continuous f)
  rw [comp_apply, comp_apply, map_circleIntegralCLM, hcomp]
  apply congrArg (circleIntegralCLM c R)
  ext z
  simp

end ContinuousLinearMap
