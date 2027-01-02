/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant
import TauCeti.Probability.Distributions.Gaussian.HerschelMaxwell
import TauCeti.Probability.Distributions.Rademacher.Gaussian

/-!
# A check for the Herschel–Maxwell theorem

The Herschel–Maxwell theorem needs dimension at least two. In dimension one the only linear
isometries are the identity and the negation, so every symmetric law is invariant under all of
them. The law of a fair random sign is symmetric and is not normal.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.HerschelMaxwell

/-- A one-dimensional random vector whose coordinate is a fair random sign has independent
coordinates and a law that is invariant under every linear isometry, but its coordinate is not
normal. So the conclusion of the Herschel–Maxwell theorem fails in dimension one. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : HasLaw (fun ω ↦ X ω 0) rademacherMeasure P) :
    iIndepFun (fun i ω ↦ X ω i) P ∧
      (∀ L : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1),
        P.map (fun ω ↦ L (X ω)) = P.map X) ∧
      ¬ ∃ v : ℝ≥0, ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 v) P := by
  have := hX.isProbabilityMeasure
  refine ⟨.of_subsingleton, fun L ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · rcases L.eq_refl_or_eq_neg (by simp) with rfl | rfl
    · rfl
    · -- `X` is the image of its coordinate under `x ↦ !₂[x]`, and `-X` that of its negative.
      have hneg : HasLaw (fun ω ↦ -X ω 0) rademacherMeasure P :=
        (HasLaw.mk measurable_neg.aemeasurable rademacherMeasure_map_neg).fun_comp hX
      have h := ((hneg.identDistrib hX).comp
        (u := fun x ↦ (!₂[x] : EuclideanSpace ℝ (Fin 1))) (by fun_prop)).map_eq
      convert h using 2 <;> ext ω i <;> simp [Subsingleton.elim i 0]
  · exact not_isGaussian_rademacherMeasure
      (hX.map_eq ▸ (hv 0).hasGaussianLaw.isGaussian_map)

end TauCeti.Examples.HerschelMaxwell
