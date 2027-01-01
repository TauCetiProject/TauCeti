/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Congruence
public import TauCeti.Probability.Process.LocalProperty
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Probability.Martingale.RightContinuousFiltration
import TauCeti.Probability.Process.Filtration.Version
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Predictable and continuous versions of local martingales

A native local martingale whose paths almost surely have no jumps from the left has a predictable,
indistinguishable version which is again a native local martingale on the original
filtration. The time index is a linear order with a least element and a second-countable order
topology. No jump from the left means that the path is left-continuous and takes the same value at
two consecutive times `s ⋖ t`. On a densely ordered index such as `ℝ≥0` there are no
consecutive times, and this is left continuity; in particular the result applies there to
almost-surely continuous local martingales. On `ℕ`, where every path is left-continuous, it says
that the path is constant. The result supplies representatives suitable for stopped evaluation and
stochastic integration without completing or enlarging the filtration.

Native locality alone does not imply adaptation of the original process: its stopped
stages can hide arbitrary changes on exceptional sample points. We first use
`ProbabilityTheory.Locally.exists_stronglyAdapted_ae_eq` to recover an adapted
representative from those stages. The predictable-version theorem for adapted
processes with such paths then applies, and progressive congruence preserves locality.
All comparisons hold simultaneously in time outside one common null set, rather than
only almost surely at each deterministic time.

No moment assumption on the initial value, finiteness assumption on the measure,
completeness, or right continuity of the filtration is required. The selected version
need not have these path properties on the exceptional null set.

A version with *all* paths continuous exists if the null events are known at all times: if the paths
are almost surely continuous, then there is such a version which is adapted to the filtration with
the ambient-measurable null events adjoined. Under a finite measure it is a native local martingale
for the right-continuous hull of that filtration. If the time order is conditionally complete, as
`ℝ≥0` is, then first entrance times of such a version into open sets are stopping times of this
hull.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §5.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Locally

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} {X : ι → Ω → E}

/-- A native local martingale whose paths are almost surely left-continuous, with the same value at
any two consecutive times `s ⋖ t`, has a predictable indistinguishable version which remains a
native local martingale for the same measure and filtration. Literal adaptation of the original
process is not assumed. The condition on consecutive times is void on a densely ordered index. -/
theorem exists_isStronglyPredictable_indist_locally_martingale_of_ae_isLeftContinuous_of_covBy
    (hX : Locally (fun U ↦ Martingale U ℱ P) ℱ X P)
    (hc : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ X t ω))
    (hcov : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → X t ω = X s ω) :
    ∃ Y : ι → Ω → E, IsStronglyPredictable ℱ Y ∧ Y ≡ᵐ[P] X ∧
      Locally (fun U ↦ Martingale U ℱ P) ℱ Y P := by
  borelize ι
  obtain ⟨Z, hZ, hZX⟩ := hX.exists_stronglyAdapted_ae_eq fun _ h ↦ h.stronglyAdapted
  have hcZ : ∀ᵐ ω ∂P, IsLeftContinuous (fun t ↦ Z t ω) := by
    filter_upwards [hc, hZX] with ω hω heq
    simpa only [funext heq] using hω
  have hcovZ : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → Z t ω = Z s ω := by
    filter_upwards [hcov, hZX] with ω hω heq
    simpa only [heq] using hω
  obtain ⟨Y, hY, hYZ⟩ :=
    hZ.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous_of_covBy hcZ hcovZ
  have hYX : Y ≡ᵐ[P] X := hYZ.trans hZX
  exact ⟨Y, hY, hYX, hY.isStronglyProgressive.locally_martingale_of_indist hX hYX.symm⟩

/-- Let `X` be a local martingale, and let `Y` be a process indistinguishable from `X` all of whose
paths are right-continuous. If `Y` is adapted to the right-continuous hull of the filtration with
the ambient-measurable null events adjoined, then `Y` is a local martingale for this hull. The
process `X` need not be adapted. -/
theorem martingale_rightCont_ambientNullAugmentation_of_indist [IsFiniteMeasure P]
    (hX : Locally (fun U ↦ Martingale U ℱ P) ℱ X P) {Y : ι → Ω → E}
    (hY : StronglyAdapted (Filtration.ambientNullAugmentation P ℱ).rightCont Y)
    (hYc : ∀ ω, IsRightContinuous (Y · ω)) (hXY : X ≡ᵐ[P] Y) :
    Locally (fun U ↦ Martingale U (Filtration.ambientNullAugmentation P ℱ).rightCont P)
      (Filtration.ambientNullAugmentation P ℱ).rightCont Y P := by
  borelize ι
  refine (hY.isStronglyProgressive_of_isRightContinuous hYc).locally_martingale_of_indist
    (hX.martingale_ambientNullAugmentation.martingale_rightCont fun s ↦ ?_) hXY
  filter_upwards [hXY] with ω hω
  simpa only [funext hω] using hYc ω s

/-- **A continuous version of a local martingale on the right-continuous hull of the
ambient-measurable null augmentation.** Let `X` be a local martingale whose paths are almost surely
continuous. Then `X` is indistinguishable from a process all of whose paths are continuous, which is
adapted to the filtration with the ambient-measurable null events adjoined, and which is a local
martingale for the right-continuous hull of this filtration. Neither the filtration nor the measure
is completed, and the process `X` need not be adapted. -/
theorem exists_continuous_indist_locally_martingale_rightCont_ambientNullAugmentation
    [IsFiniteMeasure P] (hX : Locally (fun U ↦ Martingale U ℱ P) ℱ X P)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∃ Y : ι → Ω → E, StronglyAdapted (Filtration.ambientNullAugmentation P ℱ) Y ∧
      (∀ ω, Continuous (Y · ω)) ∧ Y ≡ᵐ[P] X ∧
      Locally (fun U ↦ Martingale U (Filtration.ambientNullAugmentation P ℱ).rightCont P)
        (Filtration.ambientNullAugmentation P ℱ).rightCont Y P := by
  obtain ⟨Z, hZ, hZX⟩ := hX.exists_stronglyAdapted_ae_eq fun _ h ↦ h.stronglyAdapted
  have hcZ : ∀ᵐ ω ∂P, Continuous (Z · ω) := by
    filter_upwards [hc, hZX] with ω hω heq
    simpa only [funext heq] using hω
  obtain ⟨Y, hY, hYc, hZY⟩ := hZ.exists_ambientNullAugmentation_indist_forall_of_ae
    ⟨fun _ ↦ 0, continuous_const⟩ hcZ
  have hYX : Y ≡ᵐ[P] X := hZY.symm.trans hZX
  exact ⟨Y, hY, hYc, hYX, hX.martingale_rightCont_ambientNullAugmentation_of_indist
    (fun t ↦ (hY t).mono (Filtration.le_rightCont _ t)) (fun ω ↦ (hYc ω).isRightContinuous)
    hYX.symm⟩

end ProbabilityTheory.Locally
