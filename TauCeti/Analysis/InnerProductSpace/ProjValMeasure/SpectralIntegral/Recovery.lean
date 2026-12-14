/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Recovery after measurable spectral reindexing

Two measurable real-valued coordinates on the same parameter space produce the same transported
projection-valued measure exactly when they agree PVM-almost everywhere. The same condition
characterizes equality of their entire coordinate spectral integrals, including maximal domains
and actions.

The identity-coordinate special cases characterize precisely when a measurable reindexing
preserves the original real PVM and its coordinate operator: exactly when it agrees with the
identity PVM-almost everywhere. No injectivity, separability or boundedness premise is imposed on
the coordinate maps or Hilbert space.

## References

* K. Schmüdgen, Unbounded Self-adjoint Operators on Hilbert Space, Section 5.2,
  for spectral reindexing and recovery of spectral representations.
-/

public section

open MeasureTheory Filter

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real-coordinate spectral integrals transported along two measurable maps agree exactly
when those maps agree PVM-almost everywhere. The operator equality includes maximal domains. -/
theorem spectralIntegral_ofReal_map_eq_map_iff (P : ProjValMeasure X H) {φ ψ : X → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (P.map φ hφ).spectralIntegral (fun t : ℝ => (t : ℂ))
        Complex.continuous_ofReal.measurable =
      (P.map ψ hψ).spectralIntegral (fun t : ℝ => (t : ℂ))
        Complex.continuous_ofReal.measurable ↔
      φ =ᶠ[P.ae] ψ := by
  rw [spectralIntegral_map, spectralIntegral_map,
    spectralIntegral_eq_spectralIntegral_iff]
  constructor
  · intro hcomp
    exact hcomp.mono fun t ht => Complex.ofReal_inj.mp ht
  · intro hcomp
    exact hcomp.mono fun t ht => congrArg (fun s : ℝ => (s : ℂ)) ht

/-- Two measurable real-valued maps transport a PVM to the same real PVM exactly when they agree
PVM-almost everywhere. -/
theorem map_eq_map_iff (P : ProjValMeasure X H) {φ ψ : X → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    P.map φ hφ = P.map ψ hψ ↔ φ =ᶠ[P.ae] ψ := by
  constructor
  · intro hP
    apply (P.spectralIntegral_ofReal_map_eq_map_iff hφ hψ).mp
    exact congrArg (fun Q : ProjValMeasure ℝ H =>
      Q.spectralIntegral (fun t : ℝ => (t : ℂ))
        Complex.continuous_ofReal.measurable) hP
  · exact P.map_congr_ae hφ hψ

/-- A measurable reindexing preserves the entire coordinate operator iff it is PVM-a.e. the
identity. The equality compares both maximal domains and actions. -/
theorem spectralIntegral_ofReal_map_eq_iff (P : ProjValMeasure ℝ H) {φ : ℝ → ℝ}
    (hφ : Measurable φ) :
    (P.map φ hφ).spectralIntegral (fun t : ℝ => (t : ℂ))
        Complex.continuous_ofReal.measurable =
      P.spectralIntegral (fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.measurable ↔
      φ =ᶠ[P.ae] id := by
  simpa only [map_id] using P.spectralIntegral_ofReal_map_eq_map_iff hφ measurable_id

/-- A measurable map preserves a real PVM iff it agrees PVM-a.e. with the identity. -/
theorem map_eq_self_iff (P : ProjValMeasure ℝ H) {φ : ℝ → ℝ}
    (hφ : Measurable φ) :
    P.map φ hφ = P ↔ φ =ᶠ[P.ae] id := by
  simpa only [map_id] using P.map_eq_map_iff hφ measurable_id

end TauCeti.ProjValMeasure
