/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Recovery after measurable spectral reindexing

Two measurable maps recover a real PVM exactly when their composition is the identity
PVM-almost everywhere. The same condition characterizes recovery of the entire coordinate
spectral integral, including its original maximal domain and action.

No injectivity, separability or boundedness premise is imposed on the maps or Hilbert space.
The proof uses diagonal-measure transport, exact spectral change of variables and injectivity
of the measurable spectral calculus modulo PVM-almost-everywhere equality.

## References

* K. Schmüdgen, Unbounded Self-adjoint Operators on Hilbert Space, Section 5.2,
  for spectral reindexing and recovery of spectral representations.
-/

public section

open MeasureTheory Filter

namespace TauCeti.ProjValMeasure

variable {Y H : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two measurable maps recover a real PVM iff their composition is the identity PVM-a.e. -/
theorem map_map_eq_self_iff (P : ProjValMeasure ℝ H) {κ : ℝ → Y} {g : Y → ℝ}
    (hκ : Measurable κ) (hg : Measurable g) :
    (P.map κ hκ).map g hg = P ↔ g ∘ κ =ᶠ[P.ae] id := by
  constructor
  · intro hP
    have heq := congrArg (fun Q : ProjValMeasure ℝ H =>
      Q.spectralIntegral (fun t : ℝ => (t : ℂ))
        Complex.continuous_ofReal.measurable) hP
    rw [map_map, spectralIntegral_map, spectralIntegral_eq_spectralIntegral_iff] at heq
    exact heq.mono fun t ht => Complex.ofReal_inj.mp ht
  · intro hcomp
    rw [map_map]
    exact (P.map_congr_ae (hg.comp hκ) measurable_id hcomp).trans P.map_id

/-- Recovery of the entire real-coordinate spectral integral is equivalent to PVM-a.e.
recovery of the original parameter. The operator equality includes both maximal domains. -/
theorem spectralIntegral_ofReal_map_map_eq_iff (P : ProjValMeasure ℝ H)
    {κ : ℝ → Y} {g : Y → ℝ} (hκ : Measurable κ) (hg : Measurable g) :
    ((P.map κ hκ).map g hg).spectralIntegral (fun t : ℝ => (t : ℂ))
        Complex.continuous_ofReal.measurable =
      P.spectralIntegral (fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.measurable ↔
      g ∘ κ =ᶠ[P.ae] id := by
  rw [map_map, spectralIntegral_map, spectralIntegral_eq_spectralIntegral_iff]
  constructor
  · intro hcomp
    exact hcomp.mono fun t ht => Complex.ofReal_inj.mp ht
  · intro hcomp
    exact hcomp.mono fun t ht => congrArg (fun s : ℝ => (s : ℂ)) ht

end TauCeti.ProjValMeasure
