/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import TauCeti.Probability.Process.Indistinguishable

/-!
# Adapted versions with a path property on every sample point

If almost every path of a strongly adapted process has a property, and some function of time has
this property, then the process is indistinguishable from one for which every path has it, and which
is strongly adapted to the filtration with the ambient-measurable null events adjoined
(`MeasureTheory.StronglyAdapted.exists_ambientNullAugmentation_indist_forall_of_ae`). The ambient
measurable space is not completed. This passes from almost surely right-continuous paths to
right-continuous paths. A strongly adapted process with right-continuous paths is strongly
progressive if the time index is a second-countable linear order with the order topology and
measurable open sets, and the state space is pseudometrizable
(`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous`).

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §2.7.A.
-/

public section

open ProbabilityTheory

namespace MeasureTheory

/-- If almost every path of a strongly adapted process `X` has a property `p` that some function
has, then `X` is indistinguishable from a process for which every path has the property `p`, and
which is strongly adapted to the filtration with the ambient-measurable null events adjoined. -/
theorem StronglyAdapted.exists_ambientNullAugmentation_indist_forall_of_ae {ι Ω E : Type*}
    [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace E] {ℱ : Filtration ι mΩ}
    {p : (ι → E) → Prop} (hp : ∃ f, p f) {X : ι → Ω → E} (hX : StronglyAdapted ℱ X)
    (h : ∀ᵐ ω ∂P, p (X · ω)) :
    ∃ Y : ι → Ω → E, StronglyAdapted (Filtration.ambientNullAugmentation P ℱ) Y ∧
      (∀ ω, p (Y · ω)) ∧ X ≡ᵐ[P] Y := by
  classical
  obtain ⟨f, hf⟩ := hp
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨fun t ω ↦ if ω ∈ N then f t else X t ω, fun t ↦ ?_, fun ω ↦ ?_, ?_⟩
  · exact stronglyMeasurable_const.ite
      (Filtration.measurableSet_ambientNullAugmentation_of_null P ℱ t hNm hN0)
      ((hX t).mono ((Filtration.ambientNullAugmentation P).le_closure ℱ t))
  · by_cases hω : ω ∈ N
    · simpa only [hω, ite_true] using hf
    · simpa only [hω, ite_false] using not_not.1 fun h ↦ hω (hN h)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp only [hω, ite_false]

end MeasureTheory
