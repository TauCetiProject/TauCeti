/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Positive self-adjoint square roots

The construction uses the spectral multiplier `t ↦ sqrt (max t 0)` on its full
finite-first-moment domain. Nonnegativity of a real spectral multiplier is proved
on its actual domain by its diagonal scalar integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nonnegative real spectral multiplier has nonnegative diagonal forms on its
full domain. The second moment proves scalar integrability before evaluating the form. -/
theorem re_inner_spectralIntegral_ofReal_nonneg (P : ProjValMeasure X H)
    {f : X → ℝ} (hf : Measurable f) (hpos : ∀ t, 0 ≤ f t)
    (x : (P.spectralIntegral (fun t ↦ (f t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)).domain) :
    0 ≤ (inner ℂ (x : H) (P.spectralIntegral (fun t ↦ (f t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) x)).re := by
  have hs : Integrable (fun t ↦ f t ^ 2) (P.diag x) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (P.mem_spectralIntegral_domain_iff_integrable_norm_sq
        (Complex.continuous_ofReal.measurable.comp hf) (x : H)).1 x.property
  have hi : Integrable f (P.diag x) :=
    ((integrable_const (1 : ℝ)).add hs).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos t)]
        nlinarith [sq_nonneg (f t - 1 / 2)])
  have hc : (∫ t, (f t : ℂ) ∂P.diag x) = ((∫ t, f t ∂P.diag x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hi
  rw [P.inner_spectralIntegral_apply, P.integral_polarizedComplexMeasure_self, hc,
    Complex.ofReal_re]
  exact integral_nonneg hpos

end TauCeti.ProjValMeasure

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full spectral square-root operator, with zero extension on the negative half-line. -/
def positiveSqrt (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : H →ₗ.[ℂ] H :=
  (A.spectralPVM hA).spectralIntegral
    (fun t : ℝ ↦ (Real.sqrt (max t 0) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).measurable)

end LinearPMap
