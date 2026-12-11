/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Integrable

/-!
# Integral identities for complex-valued `C^n` functions from real-valued ones

Let `D` be a complex-linear map on the complex-valued `C^n` functions on a real manifold, and let
`h` be a complex-valued `C^n` function. If `∫ D u dμ = ∫ u h dμ` for every compactly supported
real-valued `u`, and `D u` is integrable for such `u`, then `∫ D g dμ = ∫ g h dμ` for every
compactly supported complex-valued `g`
(`ContMDiffMap.integral_apply_eq_integral_mul_of_forall_ofReal`): write `g = Re g + i Im g` and use
that `D` is complex-linear. This extends integral identities, such as the defining identity of a
transpose tested against the constant function `1`, from real to complex test functions.

On a compact manifold, integrating the product, `(w, v) ↦ ∫ w v dμ`, is a complex bilinear form
on the complex-valued `C^n` functions (`ContMDiffMap.integralMulₗ`). Two complex-linear maps `A`
and `B` satisfy `∫ (A u) v dμ = ∫ u (B v) dμ` for all complex-valued `u` and `v` as soon as they do
for real-valued ones (`ContMDiffMap.forall_integral_apply_mul_eq_iff_forall_ofReal`), since both
sides are complex-linear in `u` and in `v`.
-/

public section

open MeasureTheory
open scoped ContDiff Manifold

namespace ContMDiffMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

/-- If `∫ D u dμ = ∫ u h dμ` for the compactly supported real-valued `u`, and `D u` is integrable
for those `u`, then `∫ D g dμ = ∫ g h dμ` for the compactly supported complex-valued `g`, since `D`
is complex-linear and `g = Re g + i Im g`. -/
theorem integral_apply_eq_integral_mul_of_forall_ofReal
    {D : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} {h : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hreal : ∀ u : C^n⟮I, M; ℝ⟯, HasCompactSupport u →
      ∫ x, D (ContMDiffMap.ofReal u) x ∂μ = ∫ x, (u x : ℂ) * h x ∂μ)
    (hDint : ∀ u : C^n⟮I, M; ℝ⟯, HasCompactSupport u →
      Integrable (fun x ↦ D (ContMDiffMap.ofReal u) x) μ)
    {g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, D g x ∂μ = ∫ x, g x * h x ∂μ := by
  have hre := ContMDiffMap.hasCompactSupport_re hg
  have him := ContMDiffMap.hasCompactSupport_im hg
  have huh {u : C^n⟮I, M; ℝ⟯} (hu : HasCompactSupport u) :
      Integrable (fun x ↦ (u x : ℂ) * h x) μ := by
    simpa using ContMDiffMap.integrable_mul_of_hasCompactSupport (μ := μ)
      (f := ContMDiffMap.ofReal u) (g := h) (.inl (ContMDiffMap.hasCompactSupport_ofReal.2 hu))
  have hsplit : D g = D (ContMDiffMap.ofReal g.re) + Complex.I • D (ContMDiffMap.ofReal g.im) := by
    conv_lhs => rw [← ContMDiffMap.ofReal_re_add_I_smul_im g]
    rw [map_add, map_smul]
  have hg' (x : M) : g x * h x = (g.re x : ℂ) * h x + Complex.I * ((g.im x : ℂ) * h x) := by
    conv_lhs => rw [← ContMDiffMap.ofReal_re_add_I_smul_im g]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
      ContMDiffMap.ofReal_apply]
    ring
  rw [hsplit]
  simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply, hg']
  rw [integral_add (hDint _ hre) ((hDint _ him).const_mul _), integral_add (huh hre)
    ((huh him).const_mul _), integral_const_mul, integral_const_mul, hreal _ hre, hreal _ him]

section Compact

variable [CompactSpace M]

variable (μ) in
/-- Integration of the product, `(w, v) ↦ ∫ w v dμ`, as a complex bilinear form on the
complex-valued `C^n` functions on a compact manifold. -/
noncomputable def integralMulₗ :
    C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun w v ↦ ∫ x, w x * v x ∂μ)
    (fun w w' v ↦ by
      simp only [coe_add, Pi.add_apply, add_mul]
      exact integral_add (integrable_mul_of_hasCompactSupport (.inl (.of_compactSpace _)))
        (integrable_mul_of_hasCompactSupport (.inl (.of_compactSpace _))))
    (fun c w v ↦ by simp only [complex_smul_apply, smul_eq_mul, mul_assoc, integral_const_mul])
    (fun w v v' ↦ by
      simp only [coe_add, Pi.add_apply, mul_add]
      exact integral_add (integrable_mul_of_hasCompactSupport (.inl (.of_compactSpace _)))
        (integrable_mul_of_hasCompactSupport (.inl (.of_compactSpace _))))
    (fun c w v ↦ by
      simp only [complex_smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul])

/-- `integralMulₗ μ w v` is the integral `∫ w v dμ`. -/
@[simp]
theorem integralMulₗ_apply (w v : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    integralMulₗ μ w v = ∫ x, w x * v x ∂μ :=
  (rfl)

/-- The form `integralMulₗ μ` is symmetric. -/
theorem integralMulₗ_comm (w v : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    integralMulₗ μ w v = integralMulₗ μ v w := by
  simp only [integralMulₗ_apply, mul_comm (w _)]

/-- **Transposes are determined on real functions.** Complex-linear maps `A` and `B` satisfy
`∫ (A u) v dμ = ∫ u (B v) dμ` for all complex-valued `u` and `v` exactly when they do for all
real-valued `u` and `v`, since both sides are complex-linear in `u` and in `v`. -/
theorem forall_integral_apply_mul_eq_iff_forall_ofReal
    {A B : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} :
    (∀ u v : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, ∫ x, A u x * v x ∂μ = ∫ x, u x * B v x ∂μ) ↔
      ∀ u v : C^n⟮I, M; ℝ⟯, ∫ x, A (ofReal u) x * ofReal v x ∂μ =
        ∫ x, ofReal u x * B (ofReal v) x ∂μ :=
  ⟨fun h _ _ ↦ h _ _, fun h ↦ LinearMap.congr_fun₂
    (f := (integralMulₗ μ).comp A) (g := (integralMulₗ μ).compl₂ B)
    (linearMap_ext_ofReal fun u ↦ linearMap_ext_ofReal fun v ↦ h u v)⟩

end Compact

end ContMDiffMap
