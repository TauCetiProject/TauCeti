/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.MeasureTheory.Measure.Haar.MeanParallelVolume
import TauCeti.Probability.Percolation.BallUnion.Covering

/-!
# Volume fraction of Boolean models whose grains are balls

A Boolean model in the sense of `TauCeti.IsBooleanModel` has compact grains of finite mean parallel
volumes. Suppose that almost every grain `K` is the closed ball `closedBall 0 (R K)`. In dimension
`d ≥ 1` the closed union set of the model then contains a given point with the same probability as
the union of open balls with law `TauCeti.booleanLaw`, for the same intensity and radius law.

## Main results

* `TauCeti.IsBooleanModel.measure_mem_booleanClosed_eq_booleanLaw`: in dimension `d ≥ 1`, the volume
  fraction of a Boolean model of balls is the probability that the union of open balls of the same
  intensity and radius law covers a given point.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Sections 16.1 and 17.1.
-/

public section

open MeasureTheory Measure Metric Module Set TauCeti.Probability TopologicalSpace

open scoped ENNReal NNReal

attribute [local instance] TauCeti.compactsMeasurableSpace

namespace TauCeti.IsBooleanModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}
  {R : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → ℝ}

/-- **The volume fraction of a Boolean model of balls.** If almost every grain `K` of a Boolean
model in `ℝ^d`, `d ≥ 1`, is the closed ball `closedBall 0 (R K)`, then the closed union set contains
a point `x` with the same probability as the union of open balls whose centres and radii form a
Poisson process with the same intensity and the law of `R` for the radii. -/
theorem measure_mem_booleanClosed_eq_booleanLaw [IsFiniteMeasure Q]
    (h : IsBooleanModel P κ X G γ Q) (hd : d ≠ 0)
    (hR : ∀ᵐ K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ∂Q,
      (K : Set (EuclideanSpace ℝ (Fin d))) = closedBall 0 (R K))
    (x : EuclideanSpace ℝ (Fin d)) :
    P {ω | x ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))} =
      booleanLaw d γ.toNNReal (Q.map R) {μ | x ∈ μ.ballUnion} := by
  have : NeZero d := ⟨hd⟩
  have hRm := aemeasurable_of_ae_coe_eq_closedBall hR
  have hR₀ : 0 ≤ᵐ[Q] R := hR.mono fun K hK ↦ nonempty_closedBall.1 (hK ▸ K.nonempty)
  -- Both probabilities are given by the mean volume `I` of the grain.
  have hI : ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫⁻ K, ENNReal.ofReal (R K) ^ finrank ℝ (EuclideanSpace ℝ (Fin d)) ∂Q := by
    rw [← lintegral_addHaar_closedBall volume hR₀]
    exact lintegral_congr_ae (hR.mono fun K hK ↦ congrArg volume hK)
  have hfin : ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q ≠ ∞ := by
    simpa using (h.meanVolume_lt_top {0} isCompact_singleton).ne
  have hcov := (isPoissonRandomMeasure_booleanLaw d γ.toNNReal
    (Q.map R)).measure_mem_ballUnion_eq_one_sub_expNeg_of_nontrivial x
  rw [lintegral_map' (by fun_prop) hRm, ← hI] at hcov
  simp only [id_eq] at hcov
  calc P {ω | x ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}
      = ENNReal.ofReal (1 - Real.exp (-(γ *
          (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal))) := by
        rw [← h.volumeFraction x, ENNReal.ofReal_toReal (measure_ne_top P _)]
    _ = 1 - ENNReal.expNeg (γ.toNNReal * ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q) := by
        rw [← ENNReal.one_sub_expNeg_ofReal, ENNReal.ofReal_mul h.intensity_pos.le,
          ENNReal.ofReal_toReal hfin, ENNReal.ofNNReal_toNNReal]
    _ = _ := hcov.symm

end TauCeti.IsBooleanModel
