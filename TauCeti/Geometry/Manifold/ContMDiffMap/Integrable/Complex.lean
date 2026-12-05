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

end ContMDiffMap
