/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic
import TauCeti.MeasureTheory.Measure.Haar.MeanParallelVolume

/-!
# Boolean models whose grains are balls: the radius moment

A Boolean model in the sense of `TauCeti.IsBooleanModel` has compact grains of finite mean parallel
volumes. Suppose that almost every grain `K` is the closed ball `closedBall 0 (R K)`. Then the
radius `R` has a finite moment of order `d`, so a radius law `ν` with `∫ ρ ^ d ν(dρ) = ∞` is not the
radius law of any such model.

## Main results

* `TauCeti.IsBooleanModel.lintegral_ofReal_radius_pow_lt_top`: the radius of a Boolean model of
  balls has a finite moment of order `d`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Section 17.1.
-/

public section

open MeasureTheory Measure Metric Set TopologicalSpace

open scoped ENNReal

attribute [local instance] TauCeti.compactsMeasurableSpace

namespace TauCeti.IsBooleanModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}
  {R : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → ℝ}

/-- **A Boolean model of balls needs a moment of order `d`.** If almost every grain of a Boolean
model in `ℝ^d` is a closed ball about the origin, then its radius has a finite moment of order
`d`. -/
theorem lintegral_ofReal_radius_pow_lt_top (h : IsBooleanModel P κ X G γ Q)
    (hR : ∀ᵐ K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ∂Q,
      (K : Set (EuclideanSpace ℝ (Fin d))) = closedBall 0 (R K)) :
    ∫⁻ K, ENNReal.ofReal (R K) ^ d ∂Q < ∞ := by
  have := h.isProbabilityMeasure_grain
  have hvol := h.meanVolume_lt_top {0} isCompact_singleton
  rw [lintegral_congr_ae (hR.mono fun K hK ↦ by rw [hK])] at hvol
  simpa using (lintegral_addHaar_closedBall_add_lt_top_iff volume Bornology.isBounded_singleton
    (singleton_nonempty 0)).1 hvol

end TauCeti.IsBooleanModel
