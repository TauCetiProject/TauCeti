/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Real spectral projection-valued measure of a self-adjoint operator

For a bounded self-adjoint operator `Q` on a complex Hilbert space `H`, pushing its spectral
projection-valued measure `Q.spectralPVM` forward along `Complex.re` produces a real
projection-valued measure `Q.realSpectralPVM hQ : TauCeti.ProjValMeasure ℝ H`.

## Main declarations

* `ContinuousLinearMap.realSpectralPVM`: the real spectral projection-valued measure of a bounded
  self-adjoint operator.
* `ContinuousLinearMap.realSpectralPVM_eq_map`, `ContinuousLinearMap.realSpectralPVM_proj`,
  `ContinuousLinearMap.realSpectralPVM_diag`: characteristic pushforward, projection, and
  diagonal-measure equations.
* `ContinuousLinearMap.realSpectralPVM_proj_eq_one_of_spectrum_subset`: any measurable set
  containing `Complex.re '' spectrum ℂ Q` has spectral projection `1`.
* `ContinuousLinearMap.realSpectralPVM_proj_singleton_one`: for an orthogonal projection `Q`,
  the spectral projection at `{1}` is `Q`.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer, 1990, §IX.2.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  rev. ed., Academic Press, 1980, §VII.2.
-/

public section

open MeasureTheory Set TauCeti

universe u

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real spectral projection-valued measure of a bounded self-adjoint operator `Q`, obtained
by pushing `Q.spectralPVM` forward along `Complex.re`. -/
noncomputable def realSpectralPVM (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    ProjValMeasure ℝ H :=
  letI := hQ.isStarNormal
  Q.spectralPVM.map (fun z : spectrum ℂ Q ↦ (z : ℂ).re)
    (Complex.continuous_re.comp continuous_subtypeVal).measurable

theorem realSpectralPVM_eq_map (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) :
    Q.realSpectralPVM hQ =
      letI := hQ.isStarNormal
      Q.spectralPVM.map (fun z : spectrum ℂ Q ↦ (z : ℂ).re)
        (Complex.continuous_re.comp continuous_subtypeVal).measurable :=
  (rfl)

theorem realSpectralPVM_proj (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (E : Set ℝ) (hE : MeasurableSet E) :
    (Q.realSpectralPVM hQ).proj E hE =
      letI := hQ.isStarNormal
      Q.spectralPVM.proj ((fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' E)
        ((Complex.continuous_re.comp continuous_subtypeVal).measurable hE) := by
  let := hQ.isStarNormal
  rw [realSpectralPVM_eq_map, ProjValMeasure.map_proj]

theorem realSpectralPVM_diag (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q) (ξ : H) :
    (Q.realSpectralPVM hQ).diag ξ =
      letI := hQ.isStarNormal
      (Q.diagMeasure ξ).map (fun z : spectrum ℂ Q ↦ (z : ℂ).re) := by
  let := hQ.isStarNormal
  rw [realSpectralPVM_eq_map, ProjValMeasure.map_diag, Q.spectralPVM_diag]

/-- Any measurable subset of `ℝ` containing the real part of the spectrum of a bounded
self-adjoint operator `Q` has spectral projection `1`. -/
theorem realSpectralPVM_proj_eq_one_of_spectrum_subset (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    {E : Set ℝ} (hE : MeasurableSet E) (hsub : Complex.re '' spectrum ℂ Q ⊆ E) :
    (Q.realSpectralPVM hQ).proj E hE = 1 := by
  let := hQ.isStarNormal
  have hpre : (fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' E = Set.univ := by
    ext z
    simp only [mem_preimage, mem_univ, iff_true]
    exact hsub ⟨z, z.property, rfl⟩
  rw [realSpectralPVM_eq_map, ProjValMeasure.map_proj]
  exact (Q.spectralPVM.proj_congr hpre _ MeasurableSet.univ).trans Q.spectralPVM.proj_univ

/-- For an orthogonal projection `Q`, the spectral projection of
`Q.realSpectralPVM hQ.isSelfAdjoint` at the singleton `{1}` is `Q` itself. -/
theorem realSpectralPVM_proj_singleton_one (Q : H →L[ℂ] H) (hQ : IsStarProjection Q) :
    (Q.realSpectralPVM hQ.isSelfAdjoint).proj {1} (measurableSet_singleton 1) = Q := by
  let := hQ.isSelfAdjoint.isStarNormal
  rw [realSpectralPVM_eq_map, ProjValMeasure.map_proj, ← Q.borelCalculus_indicator]
  have hfun : BoundedBorelFunction.indicator ((fun z : spectrum ℂ Q ↦ (z : ℂ).re) ⁻¹' {1})
      ((Complex.continuous_re.comp continuous_subtypeVal).measurable (measurableSet_singleton 1))
      1 = Q.spectrumId := by
    ext z
    rw [BoundedBorelFunction.indicator_apply, ContinuousLinearMap.spectrumId_apply]
    rcases hQ.isIdempotentElem.spectrum_subset ℂ z.property with h0 | h1
    · simp [h0]
    · simp [Set.mem_singleton_iff.1 h1]
  rw [hfun, Q.borelCalculus_spectrumId]

end ContinuousLinearMap
