/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Dynamics.Entropy.Equicontinuous

/-!
# Checks: transitivity is needed for unique equilibrium states

A topologically transitive homeomorphism of a nonempty compact metric space with hyperbolic local
product structure has a unique measure of maximal entropy
(`Homeomorph.HasHyperbolicLocalProductStructure.existsUnique_isMeasureOfMaximalEntropy`). The
transitivity hypothesis cannot be dropped. Every homeomorphism of a finite metric space has
hyperbolic local product structure (`Homeomorph.hasHyperbolicLocalProductStructure_of_finite`).
The identity of a compact space has entropy `0`, so every probability measure, in particular
every point mass, is a measure of maximal entropy. On a finite space with at least two points the
identity therefore has hyperbolic local product structure and several measures of maximal entropy.

## Main results

In the namespace `TauCeti.Examples.LocalProductEquilibrium`:

* `isMeasureOfMaximalEntropy_refl`: for the identity of a compact space, every probability measure
  is a measure of maximal entropy.
* `not_existsUnique_isMeasureOfMaximalEntropy_refl`: on a space with at least two points, the
  identity does not have a unique measure of maximal entropy.
-/

public section

open Dynamics MeasureTheory Set

namespace TauCeti.Examples.LocalProductEquilibrium

variable {X : Type*}

variable [UniformSpace X] [MeasurableSpace X]

/-- A probability measure is a measure of maximal entropy for the identity exactly when the identity
has topological entropy `0`: every probability measure is invariant and has entropy `0`. -/
theorem isMeasureOfMaximalEntropy_refl_iff {μ : ProbabilityMeasure X} :
    IsMeasureOfMaximalEntropy (Homeomorph.refl X) μ ↔ coverEntropy (id : X → X) univ = 0 := by
  rw [Homeomorph.refl_apply, isMeasureOfMaximalEntropy_def, measureEntropy_id,
    EReal.coe_ennreal_zero, eq_comm]
  exact and_iff_right (mem_invariantProbabilities.2 (.id _))

/-- For the identity of a compact space, every probability measure is a measure of maximal
entropy: both its entropy and the topological entropy are `0`. -/
theorem isMeasureOfMaximalEntropy_refl [CompactSpace X] (μ : ProbabilityMeasure X) :
    IsMeasureOfMaximalEntropy (Homeomorph.refl X) μ := by
  have : Nonempty X := μ.nonempty
  refine isMeasureOfMaximalEntropy_refl_iff.2 (coverEntropy_eq_zero_of_uniformEquicontinuous
    (fun U hU ↦ Filter.mem_of_superset hU fun _ h _ ↦ ?_) isCompact_univ.totallyBounded
    univ_nonempty)
  simpa only [Function.iterate_id, id_eq] using h

/-- **Check: transitivity is needed.** On a space with at least two points, whose measurable
structure separates points, the identity does not have a unique measure of maximal entropy: if it
has one, then its entropy is `0` and the point masses at two distinct points are two of them. When
the space is a finite metric space, the identity has hyperbolic local product structure
(`Homeomorph.hasHyperbolicLocalProductStructure_of_finite`). -/
theorem not_existsUnique_isMeasureOfMaximalEntropy_refl [MeasurableSpace.SeparatesPoints X]
    [Nontrivial X] : ¬ ∃! μ, IsMeasureOfMaximalEntropy (Homeomorph.refl X) μ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  rintro ⟨μ, h, hμ⟩
  have hδ (z : X) : (⟨Measure.dirac z, inferInstance⟩ : ProbabilityMeasure X) = μ :=
    hμ _ (isMeasureOfMaximalEntropy_refl_iff.2 (isMeasureOfMaximalEntropy_refl_iff.1 h))
  have := congrArg ((↑) : ProbabilityMeasure X → Measure X) ((hδ x).trans (hδ y).symm)
  exact hxy (dirac_eq_dirac_iff.1 this)

end TauCeti.Examples.LocalProductEquilibrium
