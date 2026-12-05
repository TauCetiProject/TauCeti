/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Products of unbounded spectral integrals

The actual composition of two spectral integrals has domain equal to the domain of the
right factor intersected with the domain of their product symbol. Its action there equals
the spectral integral of the product symbol.
-/

public noncomputable section

open MeasureTheory TauCeti

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact second domain condition for composing two original unbounded spectral operators. -/
theorem mem_spectralIntegral_domain_after_apply_iff (P : ProjValMeasure X H)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (x : (P.spectralIntegral g hg).domain) :
    P.spectralIntegral g hg x ∈ (P.spectralIntegral f hf).domain ↔
      (x : H) ∈ (P.spectralIntegral (f * g) (hf.mul hg)).domain := by
  rw [P.mem_spectralIntegral_domain_iff hf, P.diag_spectralIntegral hg x,
    P.mem_spectralIntegral_domain_iff (hf.mul hg)]
  rw [lintegral_withDensity_eq_lintegral_mul (P.diag (x : H))
    (f := fun t => ‖g t‖ₑ ^ 2) (g := fun t => ‖f t‖ₑ ^ 2)
    (hg.eNorm.pow_const 2) (hf.eNorm.pow_const 2)]
  simp only [Pi.mul_apply, eNorm_mul, mul_pow, mul_comm]

/-- The actual unbounded product action, with the product-domain proof obtained first. -/
theorem spectralIntegral_mul_apply (P : ProjValMeasure X H)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (x : (P.spectralIntegral g hg).domain)
    (hx : P.spectralIntegral g hg x ∈ (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f hf ⟨P.spectralIntegral g hg x, hx⟩ =
      P.spectralIntegral (f * g) (hf.mul hg)
        ⟨x, (P.mem_spectralIntegral_domain_after_apply_iff hf hg x).mp hx⟩ := by
  apply ext_inner_left ℂ
  intro y
  rw [P.inner_spectralIntegral_apply hf,
    P.polarizedComplexMeasure_spectralIntegral_right hg y x,
    VectorMeasure.integral_withDensity_mul
      (P.integrable_polarizedComplexMeasure_of_mem_spectralIntegral_domain hg x.property y)]
  simpa only [Pi.mul_apply] using
    (P.inner_spectralIntegral_apply (hf.mul hg)
      ⟨x, (P.mem_spectralIntegral_domain_after_apply_iff hf hg x).mp hx⟩ y).symm

end TauCeti.ProjValMeasure
