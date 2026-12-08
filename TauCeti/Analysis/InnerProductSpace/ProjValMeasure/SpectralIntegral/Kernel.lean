/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null

/-!
# Kernels of unbounded spectral integrals

The kernel of a measurable spectral multiplier is the range of the projection
of its zero set. The kernel is taken in the ambient Hilbert space, using the
existing partial-linear-map kernel; no domain membership is assumed of a vector
in the membership criteria below.

The proof combines the existing vectorwise almost-everywhere zero criterion,
almost-everywhere domain congruence, and the fixed-vector criterion for spectral
projections. This supplies the zero-set step in spectral-atom and eigenspace
calculations.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An ambient vector belongs to the kernel precisely when the symbol is zero
almost everywhere for its diagonal measure. This condition also gives domain membership. -/
theorem mem_ker_spectralIntegral_iff_ae_eq_zero (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (x : H) :
    x ∈ (P.spectralIntegral f hf).ker ↔ f =ᵐ[P.diag x] 0 := by
  rw [LinearPMap.mem_ker_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩
    exact (P.spectralIntegral_apply_eq_zero_iff hf y).1 hy
  · intro h
    have hxZero : x ∈ (P.spectralIntegral (0 : X → ℂ) measurable_const).domain := by
      rw [P.spectralIntegral_zero]
      trivial
    have hx : x ∈ (P.spectralIntegral f hf).domain :=
      (P.mem_spectralIntegral_domain_congr_ae (g := 0) hf measurable_const h).2 hxZero
    exact ⟨⟨x, hx⟩, rfl, (P.spectralIntegral_apply_eq_zero_iff hf ⟨x, hx⟩).2 h⟩

/-- Kernel membership is equivalent to being fixed by the zero-set projection. -/
theorem mem_ker_spectralIntegral_iff_proj_eq_self (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (x : H) :
    x ∈ (P.spectralIntegral f hf).ker ↔
      P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) x = x := by
  let hZ : MeasurableSet {t | f t = 0} := hf (measurableSet_singleton 0)
  rw [P.mem_ker_spectralIntegral_iff_ae_eq_zero hf]
  change (∀ᵐ t ∂P.diag x, f t = 0) ↔ P.proj {t | f t = 0} hZ x = x
  exact MeasureTheory.ae_iff.trans (P.proj_apply_eq_self_iff hZ x).symm

/-- The ambient kernel is the range of the zero-set spectral projection. -/
theorem ker_spectralIntegral (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) :
    (P.spectralIntegral f hf).ker =
      LinearMap.range (P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) : H →ₗ[ℂ] H) := by
  ext x
  rw [P.mem_ker_spectralIntegral_iff_proj_eq_self hf]
  constructor
  · intro hx
    exact ⟨x, hx⟩
  · rintro ⟨y, rfl⟩
    exact P.proj_apply_proj _ _ y

/-- The spectral integral is injective on its actual domain precisely when its
zero-set projection vanishes. No pointwise nonvanishing hypothesis is required. -/
theorem injective_spectralIntegral_iff_proj_eq_zero (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    Function.Injective (P.spectralIntegral f hf) ↔
      P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0 := by
  rw [← LinearPMap.ker_eq_bot, P.ker_spectralIntegral hf]
  exact (P.proj_eq_zero_iff_range_eq_bot (hf (measurableSet_singleton 0))).symm

end TauCeti.ProjValMeasure
