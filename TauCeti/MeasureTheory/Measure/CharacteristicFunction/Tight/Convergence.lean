/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Characteristic functions and weak convergence of tight families

In a finite-dimensional inner product space, pointwise convergence of characteristic functions to a
characteristic function implies weak convergence (Lévy's continuity theorem, Mathlib's
`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun`). In infinite dimension this fails,
for instance for the Dirac masses at the vectors of an orthonormal sequence, whose characteristic
functions converge to `1`. It holds for tight families in every real inner product space, and then
the limit function is automatically a characteristic function.

By Prokhorov's theorem a tight family stays in a compact set of measures that are all concentrated
on one countable union of compact sets. Measures concentrated on a separable set are determined by
their characteristic functions, so the family has only one cluster point.

## Main results

* `MeasureTheory.ProbabilityMeasure.exists_tendsto_of_isTightMeasureSet_of_tendsto_charFun`: a
  tight family whose characteristic functions converge pointwise converges weakly, and the limit of
  the characteristic functions is that of the weak limit.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_tendsto_charFun`: in a separable
  space, a tight family whose characteristic functions converge pointwise to that of `μ₀` converges
  weakly to `μ₀`.

## References

* B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), file
  `CKSD/Nonparametric/HighDimensional/HilbertCLT.lean`, from which the statements are extracted and
  generalized.
-/

public section

open Filter
open scoped Topology RealInnerProductSpace

namespace MeasureTheory.ProbabilityMeasure

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {l : Filter ι} {μ : ι → ProbabilityMeasure E}

/-- **Lévy's continuity theorem for tight families.** In a real inner product space, a tight family
of probability measures whose characteristic functions converge pointwise to a function `φ`
converges weakly to a probability measure with characteristic function `φ`. -/
theorem exists_tendsto_of_isTightMeasureSet_of_tendsto_charFun [l.NeBot]
    (hμ : IsTightMeasureSet (Set.range fun i ↦ (μ i : Measure E))) {φ : E → ℂ}
    (h : ∀ t, Tendsto (fun i ↦ charFun (μ i : Measure E) t) l (𝓝 (φ t))) :
    ∃ μ₀ : ProbabilityMeasure E, charFun (μ₀ : Measure E) = φ ∧ Tendsto μ l (𝓝 μ₀) := by
  have hφ {ν : ProbabilityMeasure E} (hν : MapClusterPt ν l μ) : charFun (ν : Measure E) = φ := by
    obtain ⟨U, hU, hUν⟩ := mapClusterPt_iff_ultrafilter.1 hν
    exact funext fun t ↦ tendsto_nhds_unique
      (TauCeti.tendsto_charFun_apply_of_tendsto hUν tendsto_const_nhds) ((h t).mono_left hU)
  obtain ⟨μ₀, hT₀, hcl⟩ := TauCeti.exists_mapClusterPt_of_isTightMeasureSet (l := l) hμ
  refine ⟨μ₀, hφ hcl, (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_⟩
  obtain ⟨ν, hT, hν⟩ := TauCeti.exists_mapClusterPt_of_isTightMeasureSet (l := ↑U) hμ
  obtain ⟨K, hK, -, hsupp⟩ := (hT.union hT₀).exists_seq_isCompact_measure_compl_le
  have heq : ν = μ₀ := toMeasure_injective (Measure.ext_of_charFun_of_isSeparable
    (.iUnion fun n ↦ (hK n).isSeparable) (hsupp _ (.inl rfl)) (hsupp _ (.inr rfl))
    ((hφ (hν.mono hU)).trans (hφ hcl).symm))
  rw [← heq]
  exact Ultrafilter.clusterPt_iff (f := U.map μ) |>.mp hν

/-- **Lévy's continuity theorem for tight families, with a given limit.** In a separable real inner
product space, a tight family of probability measures whose characteristic functions converge
pointwise to the characteristic function of a probability measure `μ₀` converges weakly to `μ₀`. -/
theorem tendsto_of_isTightMeasureSet_of_tendsto_charFun [SecondCountableTopology E]
    (hμ : IsTightMeasureSet (Set.range fun i ↦ (μ i : Measure E))) {μ₀ : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun i ↦ charFun (μ i : Measure E) t) l (𝓝 (charFun (μ₀ : Measure E) t))) :
    Tendsto μ l (𝓝 μ₀) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  obtain ⟨ν, hν, hlim⟩ := exists_tendsto_of_isTightMeasureSet_of_tendsto_charFun hμ h
  rwa [toMeasure_injective (Measure.ext_of_charFun_of_secondCountable hν)] at hlim

end MeasureTheory.ProbabilityMeasure
