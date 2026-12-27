/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Local.Basic

import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.Probability.Martingale.DensityProcess.Stopping
import TauCeti.Probability.Process.LocalProperty.ChangeOfMeasure
import TauCeti.Probability.Process.Progressive

/-!
# Local martingales under a change of measure

Let `P` and `Q` be finite measures and let `Z` be an adapted real process such that `Z t` is a
density of `Q` with respect to `P` on `ℱ t`, for every `t`. For an adapted càdlàg process `X` with
values in a real Banach space:

* if `Z` is nonnegative with right-continuous paths and `Z X` is a local martingale for `P`, then
  `X` is a local martingale for `Q`;
* if each `Z t` is positive `P`-almost surely and `Z` has càdlàg paths, then `X` is a local
  martingale for `Q` if and only if `Z X` is a local martingale for `P`.

Here "nonnegative" also refers to each `Z t`, `P`-almost surely. The measure `Q` need not be
absolutely continuous with respect to `P` on the whole σ-algebra, so the results apply to a measure
constructed from its densities on all finite horizons. When `Q = P.withDensity w` with `w ≠ 0`
almost everywhere, every adapted càdlàg version `Z` of the conditional expectations of `w` may be
used. The filtration need be neither complete nor right-continuous.

## Main results

* `ProbabilityTheory.IsLocalMartingale.of_smul_of_forall_setLIntegral_eq`: the implication for a
  nonnegative density process.
* `ProbabilityTheory.isLocalMartingale_iff_isLocalMartingale_smul_of_forall_setLIntegral_eq`: the
  equivalence for a positive density process.
* `ProbabilityTheory.isLocalMartingale_withDensity_iff`: the equivalence for `P.withDensity w`.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter III, §3.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition, Springer,
  1991, §3.5.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsFiniteMeasure P]
  [IsFiniteMeasure Q] {ℱ : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {Z : ι → Ω → ℝ} {X : ι → Ω → E}

/-- Suppose that the adapted process `Z` is nonnegative with right-continuous paths and that `Z t`
is a density of `Q` with respect to `P` on `ℱ t` for every `t`. If `X` is adapted and càdlàg and
`Z X` is a local martingale for `P`, then `X` is a local martingale for `Q`. -/
theorem IsLocalMartingale.of_smul_of_forall_setLIntegral_eq
    (hZX : IsLocalMartingale (fun t ω ↦ Z t ω • X t ω) ℱ P)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, IsCadlag (X · ω)) (hZ : StronglyAdapted ℱ Z)
    (hZc : ∀ ω, IsRightContinuous (Z · ω)) (hZ0 : ∀ t, 0 ≤ᵐ[P] Z t)
    (hQ : ∀ t s, MeasurableSet[ℱ t] s → Q s = ∫⁻ ω in s, ENNReal.ofReal (Z t ω) ∂P) :
    IsLocalMartingale X ℱ Q := by
  borelize ι
  rw [isLocalMartingale_iff_locally_martingale hXc]
  obtain ⟨τ, hτ, hM⟩ := locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 hZX)
  refine locally_iff_stopIndicator.2
    ⟨τ, hτ.mono_of_forall_measurableSet fun t s hs h ↦ ?_, fun n ↦ ?_⟩
  · rw [hQ t s hs, setLIntegral_measure_zero _ _ h]
  · exact ((hX.isStronglyProgressive_of_isRightContinuous fun ω ↦
      (hXc ω).isRightContinuous).martingale_stopIndicator_iff_of_forall_setLIntegral_eq hZ hZc hZ0
        hQ (hτ.isStoppingTime n)).2 (hM n).1

/-- **Change of measure for local martingales.** Suppose that `X` and `Z` are adapted and càdlàg and
that, for every `t`, `Z t` is positive `P`-almost surely and is a density of `Q` with respect to `P`
on `ℱ t`. Then `X` is a local martingale for `Q` if and only if `Z X` is one for `P`. -/
theorem isLocalMartingale_iff_isLocalMartingale_smul_of_forall_setLIntegral_eq
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, IsCadlag (X · ω)) (hZ : StronglyAdapted ℱ Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (hZ0 : ∀ t, ∀ᵐ ω ∂P, 0 < Z t ω)
    (hQ : ∀ t s, MeasurableSet[ℱ t] s → Q s = ∫⁻ ω in s, ENNReal.ofReal (Z t ω) ∂P) :
    IsLocalMartingale X ℱ Q ↔ IsLocalMartingale (fun t ω ↦ Z t ω • X t ω) ℱ P := by
  borelize ι
  have hZ0' (t : ι) : 0 ≤ᵐ[P] Z t := (hZ0 t).mono fun _ ↦ le_of_lt
  have hZr (ω : Ω) := (hZc ω).isRightContinuous
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_smul_of_forall_setLIntegral_eq hX hXc hZ hZr hZ0' hQ⟩
  rw [isLocalMartingale_iff_locally_martingale
    fun ω ↦ (hZc ω).continuous_comp₂ (hXc ω) continuous_smul]
  obtain ⟨τ, hτ, hM⟩ := locally_iff_stopIndicator.1 (isLocalMartingale_iff.1 h)
  refine locally_iff_stopIndicator.2
    ⟨τ, hτ.mono_of_forall_measurableSet fun t s hs h ↦ ?_, fun n ↦ ?_⟩
  · rw [hQ t s hs, setLIntegral_eq_zero_iff' (ℱ.le t s hs)
      ((hZ t).mono (ℱ.le t)).measurable.ennreal_ofReal.aemeasurable] at h
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h, hZ0 t] with ω h1 h2 hω
    exact (ENNReal.ofReal_pos.2 h2).ne' (h1 hω)
  · exact ((hX.isStronglyProgressive_of_isRightContinuous fun ω ↦
      (hXc ω).isRightContinuous).martingale_stopIndicator_iff_of_forall_setLIntegral_eq hZ hZr hZ0'
        hQ (hτ.isStoppingTime n)).1 (hM n).1

omit [IsFiniteMeasure Q] in
/-- Let `w` be an almost everywhere measurable density, nonzero `P`-almost everywhere, with
`P.withDensity w` finite, and let `Z` be an adapted càdlàg process with `Z t` a version of the
conditional expectation of the real-valued function `w.toReal` given `ℱ t` for every `t`. An adapted
càdlàg process `X` is a local martingale for `P.withDensity w` if and only if `Z X` is a local
martingale for `P`. -/
theorem isLocalMartingale_withDensity_iff {w : Ω → ℝ≥0∞} (hw : AEMeasurable w P)
    [IsFiniteMeasure (P.withDensity w)] (hw0 : ∀ᵐ ω ∂P, w ω ≠ 0)
    (hX : StronglyAdapted ℱ X) (hXc : ∀ ω, IsCadlag (X · ω)) (hZ : StronglyAdapted ℱ Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (hZw : ∀ t, Z t =ᵐ[P] P[fun x ↦ (w x).toReal | ℱ t]) :
    IsLocalMartingale X ℱ (P.withDensity w) ↔
      IsLocalMartingale (fun t ω ↦ Z t ω • X t ω) ℱ P := by
  have hmass := isFiniteMeasure_withDensity_iff.mp
    (inferInstance : IsFiniteMeasure (P.withDensity w))
  have hwint := integrable_toReal_of_lintegral_ne_top hw hmass
  have hpos : ∀ᵐ ω ∂P, 0 < (w ω).toReal := by
    filter_upwards [hw0, ae_lt_top' hw hmass] with ω h1 h2 using ENNReal.toReal_pos h1 h2.ne
  refine isLocalMartingale_iff_isLocalMartingale_smul_of_forall_setLIntegral_eq hX hXc hZ hZc
    (fun t ↦ ?_) fun t s hs ↦ withDensity_apply_eq_setLIntegral_of_ae_eq_condExp (ℱ.le t) hw
      (hZw t) hs
  filter_upwards [hZw t, hwint.condExp_pos (ℱ.le t) hpos] with ω h1 h2
  rwa [h1]

end ProbabilityTheory
