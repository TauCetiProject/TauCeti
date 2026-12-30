/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Jump.Poisson
import TauCeti.Probability.LevyProcesses.Subordinator

/-!
# Spectral positivity through the Lévy–Khintchine triplet

Let `X` be a Lévy process whose law at time `1` has the triplet `T = (b, σ², ν)`. Its paths almost
surely have no negative jumps if and only if `ν` does not charge `(-∞, 0)`. This is the case
`B = (-∞, 0)` of `TauCeti.IsLevyProcess.ae_forall_sub_leftLim_notMem_iff`: for a measurable set `B`
with `0 ∉ B`, almost surely no jump of `X` lies in `B` if and only if `ν B = 0`. Together with the
characterisation of subordinators (`TauCeti.IsLevyProcess.ae_monotone_iff`), it reads the spectral
positivity of `X` off the triplet.

## Main results

* `TauCeti.IsLevyProcess.ae_forall_leftLim_le_iff`: the paths of a Lévy process almost surely have
  no negative jumps if and only if `ν (-∞, 0) = 0`.
* `TauCeti.isSpectrallyPositive_iff`: a Lévy process is spectrally positive if and only if
  `ν (-∞, 0) = 0` and at least one of the conditions `σ² = 0`, `ν` integrates `min 1 x`,
  `b - ∫_{(0, 1]} x dν ≥ 0` fails.
* `TauCeti.IsSpectrallyPositive.ae_nonneg_levyMeasure`: the Lévy measure of a spectrally positive
  Lévy process is carried by `[0, ∞)`.
* `Measurable.isSpectrallyPositive_map_cadlag_iff`: a measurable random càdlàg path is a spectrally
  positive Lévy process if and only if the coordinate process is one under its law.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorems 19.2 and 21.5.
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §8.1 (for the dual process `-X`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : LevyTriplet}

/-- **Lévy processes without negative jumps.** Let `X` be a Lévy process and `T` the triplet of the
law of `X 1`, with Lévy measure `ν`. Almost every path of `X` satisfies `X (t-) ≤ X t` at every time
`t` if and only if `ν (-∞, 0) = 0`. At `t = 0` the left limit is the value `X 0`. -/
theorem IsLevyProcess.ae_forall_leftLim_le_iff (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, ∀ t, Function.leftLim (fun s ↦ X s ω) t ≤ X t ω) ↔ T.levyMeasure (Iio 0) = 0 := by
  simpa using hX.ae_forall_sub_leftLim_notMem_iff hT measurableSet_Iio self_notMem_Iio

/-- **Spectral positivity through the triplet.** Let `X` be a Lévy process and `(b, σ², ν)` the
triplet of the law of `X 1`. Then `X` is spectrally positive if and only if `ν (-∞, 0) = 0` and the
three conditions `σ² = 0`, `ν` integrates `min 1 x`, and `b - ∫_{(0, 1]} x dν ≥ 0` do not all hold.
When `ν (-∞, 0) = 0`, these three conditions characterise the Lévy processes with nondecreasing
paths. -/
theorem isSpectrallyPositive_iff (hX : IsLevyProcess X P) (hT : HasLevyTriplet (P.map (X 1)) T) :
    IsSpectrallyPositive X P ↔ T.levyMeasure (Iio 0) = 0 ∧
      ¬ (T.gaussVar = 0 ∧ Integrable (fun x ↦ min 1 x) T.levyMeasure ∧
        0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) := by
  have hν : (∀ᵐ x ∂T.levyMeasure, 0 ≤ x) ↔ T.levyMeasure (Iio 0) = 0 := by
    simp [ae_iff, Iio_def]
  calc IsSpectrallyPositive X P
      ↔ (∀ᵐ ω ∂P, ∀ t, Function.leftLim (fun s ↦ X s ω) t ≤ X t ω) ∧
          ¬ ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω :=
        ⟨fun h ↦ ⟨h.ae_leftLim_le, h.not_ae_monotone⟩, fun h ↦ ⟨hX, h.1, h.2⟩⟩
    _ ↔ _ := by
        rw [hX.ae_forall_leftLim_le_iff hT, hX.ae_monotone_iff hT, hν]
        tauto

/-- If `X` is a spectrally positive Lévy process, then the Lévy measure of the law of `X 1` is
carried by `[0, ∞)`. -/
theorem IsSpectrallyPositive.ae_nonneg_levyMeasure (hX : IsSpectrallyPositive X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x := by
  simpa [ae_iff, Iio_def] using (hX.isLevyProcess.ae_forall_leftLim_le_iff hT).1 hX.ae_leftLim_le

/-- **The law of a spectrally positive Lévy process on the Skorokhod space.** A measurable random
càdlàg path `Y` is a spectrally positive Lévy process if and only if the coordinate process is one
under the law of `Y`. -/
theorem _root_.Measurable.isSpectrallyPositive_map_cadlag_iff {Y : Ω → Cadlag ℝ}
    (hY : Measurable Y) :
    IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) (P.map Y) ↔
      IsSpectrallyPositive (fun t ω ↦ Y ω t) P := by
  have hlevy := hY.isLevyProcess_map_cadlag_iff (P := P)
  by_cases hL : IsLevyProcess (fun t ω ↦ Y ω t) P
  · have h1 : (P.map Y).map (fun x : Cadlag ℝ ↦ x 1) = P.map (fun ω ↦ Y ω 1) :=
      Measure.map_map (Cadlag.measurable_eval 1) hY
    obtain ⟨T, hT⟩ := hL.exists_hasLevyTriplet
    have hT' : HasLevyTriplet ((P.map Y).map fun x : Cadlag ℝ ↦ x 1) T := h1.symm ▸ hT
    exact (isSpectrallyPositive_iff (hlevy.mpr hL) hT').trans (isSpectrallyPositive_iff hL hT).symm
  · exact iff_of_false (fun h ↦ hL (hlevy.mp h.isLevyProcess)) (fun h ↦ hL h.isLevyProcess)

end TauCeti
