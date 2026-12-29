/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

/-!
# Lipschitz retractions onto closed convex sets in finite dimension

In a real inner product space the nearest-point projection onto a nonempty complete convex set is a
`1`-Lipschitz retraction (`IsComplete.lipschitzWith_one_metricProj`). In a general normed space
nearest points need not be unique, and a nearest-point map need not be Lipschitz. In finite
dimension the norm is equivalent to a Euclidean one, so projecting in the Euclidean norm still
gives Lipschitz retractions, with one Lipschitz constant for all closed convex sets
(`TauCeti.exists_forall_lipschitzWith_retraction_of_convex`).

The uniformity over the sets matters when a function `f` with values in the space is replaced by
one with values in a convex set `S`, without changing it where it already takes values in `S`:
composing with the retraction multiplies quantities controlled by increments of `f`, such as a
modulus of continuity or a mean oscillation, by a constant that does not depend on `S`.

## Main declarations

* `TauCeti.exists_forall_lipschitzWith_retraction_of_convex`: on a finite-dimensional real normed
  space there is a constant `L` such that every nonempty closed convex set is the image of an
  `L`-Lipschitz retraction.
-/

public section

open scoped NNReal

namespace TauCeti

/-- **Uniformly Lipschitz retractions onto closed convex sets.** On a finite-dimensional real normed
space `F` there is a constant `L`, depending only on `F`, such that for every nonempty closed convex
set `S` some `L`-Lipschitz map `F → F` takes values in `S` and fixes every point of `S`. -/
theorem exists_forall_lipschitzWith_retraction_of_convex (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ L : ℝ≥0, ∀ {S : Set F}, S.Nonempty → IsClosed S → Convex ℝ S →
      ∃ P : F → F, LipschitzWith L P ∧ (∀ x, P x ∈ S) ∧ ∀ x ∈ S, P x = x := by
  -- Conjugate the metric projection by a linear isomorphism `e` with a Euclidean space.
  set e := toEuclidean (E := F)
  refine ⟨‖e.symm.toContinuousLinearMap‖₊ * (1 * ‖e.toContinuousLinearMap‖₊),
    fun {S} hne hS hconv => ?_⟩
  have hc : IsComplete (e.symm ⁻¹' S) := (hS.preimage e.symm.continuous).isComplete
  have hK : Convex ℝ (e.symm ⁻¹' S) := hconv.linear_preimage e.symm.toLinearMap
  have hne' : (e.symm ⁻¹' S).Nonempty := hne.preimage e.symm.surjective
  refine ⟨fun x => e.symm (metricProj (e.symm ⁻¹' S) (e x)),
    e.symm.toContinuousLinearMap.lipschitzWith.comp
      ((hc.lipschitzWith_one_metricProj hK).comp e.toContinuousLinearMap.lipschitzWith),
    fun x => metricProj_mem hne' hc hK (e x), fun x hx => ?_⟩
  beta_reduce
  rw [metricProj_eq_self_of_mem (by simpa using hx), e.symm_apply_apply]

end TauCeti
