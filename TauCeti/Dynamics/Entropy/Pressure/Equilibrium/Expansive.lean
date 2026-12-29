/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Compact
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.UpperSemicontinuous
public import TauCeti.Dynamics.Specification.Basic
import TauCeti.Dynamics.Specification.Entropy

/-!
# Equilibrium states of expansive maps

A continuous positively expansive map, or an expansive homeomorphism, of a nonempty compact
metric space has an upper semicontinuous entropy map. With the variational principle this gives,
with no further hypothesis, an equilibrium state for every continuous potential and a measure of
maximal entropy. Both statements are in the extended reals and need no finiteness of topological
entropy; it is finite for expansive homeomorphisms in any case.

For an expansive permutation of an infinite metric space with weak specification, every measure of
maximal entropy has positive entropy
(`TauCeti.IsMeasureOfMaximalEntropy.measureEntropy_pos_of_isExpansive`).

## References

* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, Theorem 8.2 (upper semicontinuity of the entropy map of an expansive homeomorphism).
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Nonempty X] {δ : ℝ}

/-- A continuous positively expansive map of a nonempty compact metric space has an equilibrium
state for every continuous potential. -/
theorem IsPositivelyExpansive.exists_isEquilibriumState {T : X → X}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) (φ : C(X, ℝ)) :
    ∃ ν, IsEquilibriumState T φ ν :=
  TauCeti.exists_isEquilibriumState hT φ (h.upperSemicontinuousOn_measureEntropy hδ hT)

/-- A continuous positively expansive map of a nonempty compact metric space has a measure of
maximal entropy. -/
theorem IsPositivelyExpansive.exists_isMeasureOfMaximalEntropy {T : X → X}
    (h : IsPositivelyExpansive T δ) (hδ : 0 < δ) (hT : Continuous T) :
    ∃ ν, IsMeasureOfMaximalEntropy T ν := by
  obtain ⟨ν, hν⟩ := h.exists_isEquilibriumState hδ hT 0
  exact ⟨ν, isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero.2 (by simpa using hν)⟩

/-- An expansive homeomorphism of a nonempty compact metric space, given as a continuous
permutation, has an equilibrium state for every continuous potential. -/
theorem IsExpansive.exists_isEquilibriumState {T : Equiv.Perm X} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) (φ : C(X, ℝ)) :
    ∃ ν, IsEquilibriumState T φ ν :=
  TauCeti.exists_isEquilibriumState hT φ (h.upperSemicontinuousOn_measureEntropy hδ hT)

/-- An expansive homeomorphism of a nonempty compact metric space, given as a continuous
permutation, has a measure of maximal entropy. -/
theorem IsExpansive.exists_isMeasureOfMaximalEntropy {T : Equiv.Perm X} (h : IsExpansive T δ)
    (hδ : 0 < δ) (hT : Continuous T) :
    ∃ ν, IsMeasureOfMaximalEntropy T ν := by
  obtain ⟨ν, hν⟩ := h.exists_isEquilibriumState hδ hT 0
  exact ⟨ν, isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero.2 (by simpa using hν)⟩

omit [CompactSpace X] [BorelSpace X] [Nonempty X] in
/-- For an expansive permutation of an infinite metric space with weak specification, every
measure of maximal entropy has positive entropy. -/
theorem IsMeasureOfMaximalEntropy.measureEntropy_pos_of_isExpansive [Infinite X]
    {T : Equiv.Perm X} {μ : ProbabilityMeasure X} (hμ : IsMeasureOfMaximalEntropy T μ)
    (h : IsExpansive T δ) (hδ : 0 < δ) (hspec : HasWeakSpecification T) :
    0 < measureEntropy (μ : Measure X) T := by
  have := hspec.coverEntropy_pos_of_isExpansive h hδ
  rw [← hμ.measureEntropy_eq] at this
  exact_mod_cast this

end TauCeti
