/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ZeroAtInfty

/-!
# Riesz derivatives of Schwartz functions

The order-`s` Riesz derivative `SchwartzMap.rieszDeriv` represents the fractional power
`(-Δ)^(s/2)` on Schwartz inputs by the Fourier multiplier `(2 * Real.pi * ‖ξ‖) ^ s`.
For `s > -dim E`, Schwartz singular-weight integrability ensures the inverse Fourier integral
converges and the operator is additive. It preserves complex scalar multiplication and zero
at every order, and at order zero it is the identity. The functions take values in a complex normed
space `F`, and the Riesz derivative of every order is bounded and uniformly continuous.
-/

public section

open FourierTransform MeasureTheory
open scoped SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The order-`s` Riesz derivative is the inverse Fourier transform of the Fourier transform
weighted by `(2 * Real.pi * ‖ξ‖) ^ s`. See `integrable_rieszDeriv_symbol_smul_fourier` for the
convergence range. The output is a function, not a Schwartz map. -/
noncomputable def rieszDeriv (f : 𝓢(E, F)) (s : ℝ) : E → F :=
  𝓕⁻ (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ)

/-- Evaluating the Riesz derivative at `x` evaluates the inverse Fourier transform of the
weighted transform at `x`. This theorem must stay out of the simp set so simplification preserves
the operator instead of expanding every application into the Fourier integral. -/
theorem rieszDeriv_apply (f : 𝓢(E, F)) (s : ℝ) (x : E) :
    f.rieszDeriv s x = 𝓕⁻ (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) x := by
  rw [rieszDeriv]

/-- The Riesz derivative of a Schwartz function is uniformly continuous at every order. -/
theorem uniformContinuous_rieszDeriv (f : 𝓢(E, F)) (s : ℝ) : UniformContinuous (f.rieszDeriv s) :=
  Real.uniformContinuous_fourierInv _

/-- The Riesz derivative of a Schwartz function is bounded at every order, by the `L¹` norm of the
weighted Fourier transform defining it. If that transform is not integrable, both are zero. -/
theorem memLp_top_rieszDeriv (f : 𝓢(E, F)) (s : ℝ) : MemLp (f.rieszDeriv s) ⊤ volume := by
  refine memLp_top_of_bound (f.uniformContinuous_rieszDeriv s).continuous.aestronglyMeasurable
    (∫ ξ, ‖(2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ‖) (ae_of_all _ fun x ↦ ?_)
  rw [rieszDeriv_apply, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-- The weighted Fourier transform defining `rieszDeriv` is integrable when the order is
strictly greater than minus the dimension. -/
theorem integrable_rieszDeriv_symbol_smul_fourier (f : 𝓢(E, F)) {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) :
    Integrable (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) := by
  have hc : 0 ≤ 2 * Real.pi := by positivity
  simp only [Real.mul_rpow hc (norm_nonneg _), mul_smul]
  apply Integrable.smul
  cases subsingleton_or_nontrivial E with
  | inr hE =>
    have hmeas : AEStronglyMeasurable (fun ξ ↦ ‖ξ‖ ^ s • 𝓕 f ξ) volume :=
      (measurable_norm.pow_const s).aestronglyMeasurable.smul (𝓕 f).continuous.aestronglyMeasurable
    apply (integrable_norm_iff hmeas).mp
    simpa only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      (𝓕 f).integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume hs
  | inl hE =>
    have hdim : Module.finrank ℝ E = 0 := Module.finrank_eq_zero_of_subsingleton ℝ E
    have hs0 : 0 < s := by simpa [hdim] using hs
    have hzero : (fun ξ : E ↦ ‖ξ‖ ^ s • 𝓕 f ξ) = 0 := by
      funext ξ
      have hξ : ξ = 0 := Subsingleton.elim _ _
      simp only [hξ, norm_zero, Real.zero_rpow hs0.ne', zero_smul, Pi.zero_apply]
    rw [hzero]
    exact integrable_zero E F volume

/-- At nonnegative orders the weighted Fourier transform defining the Riesz derivative
is continuous on the whole frequency space. -/
theorem continuous_rieszDeriv_symbol_smul_fourier (f : 𝓢(E, F)) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s • 𝓕 f ξ) := by
  have h : Continuous (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ s) :=
    Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr hs)
  exact h.smul (𝓕 f).continuous

/-- At orders strictly greater than minus the dimension, the Riesz derivative preserves sums. -/
theorem rieszDeriv_add (f g : 𝓢(E, F)) {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) :
    (f + g).rieszDeriv s = f.rieszDeriv s + g.rieszDeriv s := by
  funext x
  simp only [rieszDeriv_apply, Pi.add_apply, FourierTransform.fourier_add, _root_.add_apply,
    smul_add]
  exact congrFun ((f.integrable_rieszDeriv_symbol_smul_fourier hs).fourierInv_add
    (g.integrable_rieszDeriv_symbol_smul_fourier hs)) x

/-- The Riesz derivative commutes with complex scalar multiplication at every order. -/
@[simp] theorem rieszDeriv_smul (c : ℂ) (f : 𝓢(E, F)) (s : ℝ) :
    (c • f).rieszDeriv s = c • f.rieszDeriv s := by
  funext x
  simp only [rieszDeriv_apply, Pi.smul_apply, FourierTransform.fourier_smul, _root_.smul_apply,
    smul_comm _ c, ← Pi.smul_def, Real.fourierInv_const_smul]

/-- The Riesz derivative of the zero Schwartz function is zero at every order. -/
@[simp] theorem zero_rieszDeriv (s : ℝ) : (0 : 𝓢(E, F)).rieszDeriv s = 0 := by
  simpa only [zero_smul] using rieszDeriv_smul (0 : ℂ) (0 : 𝓢(E, F)) s

/-- The order-zero Riesz derivative is the original Schwartz function. -/
@[simp] theorem rieszDeriv_zero [CompleteSpace F] (f : 𝓢(E, F)) : f.rieszDeriv 0 = (f : E → F) := by
  have h : (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (0 : ℝ) • 𝓕 f ξ) =
      ((𝓕 f : 𝓢(E, F)) : E → F) := by
    funext ξ
    simp only [Real.rpow_zero, one_smul]
  funext x
  rw [rieszDeriv_apply, h, ← fourierInv_coe, fourierInv_fourier_eq]

/-- With an incomplete target the Bochner integral defining the Riesz derivative
is zero at every order. -/
theorem rieszDeriv_eq_zero_of_not_completeSpace (f : 𝓢(E, F)) (hF : ¬ CompleteSpace F)
    (s : ℝ) :
    f.rieszDeriv s = 0 := by
  funext x
  simp [rieszDeriv_apply, Real.fourierInv_eq, integral_of_not_completeSpace hF]

end SchwartzMap
