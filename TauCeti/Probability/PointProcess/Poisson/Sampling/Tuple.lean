/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
public import TauCeti.Probability.PointProcess.Poisson.PointProcess
import TauCeti.MeasureTheory.Integral.Lebesgue.Dirac
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Sampling a Poisson point process by finite tuples

For any topological space with a measurable space structure and any finite intensity `Λ`,
`TauCeti.Probability.IsPoissonPointProcess.map_eq_sum_map_ofTuple` expresses the process law
as a sum of images of `Λⁿ` with weights `e^{-Λ(S)} / n!`. Each tuple contributes its point
measure, preserving repeated points. The proof identifies the law by its Laplace functional.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.9 (the Laplace functional of a Poisson process).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S}

/-- The integrand of the Laplace functional at the point measure of a tuple `x` is
`∏ᵢ e^{-f(xᵢ)}`. -/
private theorem expNeg_lintegral_ofTuple {f : S → ℝ≥0∞} (hf : Measurable f) {n : ℕ}
    (x : Fin n → S) :
    (ENNReal.expNeg (∫⁻ s, f s ∂(PointMeasure.ofTuple x : Measure S)) : ℝ≥0∞) =
      ∏ i, (ENNReal.expNeg (f (x i)) : ℝ≥0∞) := by
  rw [PointMeasure.toMeasure_ofTuple, configurationMeasure_def,
    lintegral_finsetSum_dirac Finset.univ x hf, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]

/-- **The law of a Poisson point process with finite intensity `Λ`** is the mixture, with weights
`e^{-Λ(S)} / n!`, `n : ℕ`, of the images of the product measures `Λⁿ` under `x ↦ ∑ᵢ δ_{xᵢ}`. -/
theorem IsPoissonPointProcess.map_eq_sum_map_ofTuple {Λ : Measure S} [IsFiniteMeasure Λ]
    (h : IsPoissonPointProcess P N Λ) :
    P.map N = Measure.sum fun n : ℕ ↦ ((ENNReal.expNeg (Λ univ) : ℝ≥0∞) / n.factorial) •
      (Measure.pi fun _ : Fin n ↦ Λ).map PointMeasure.ofTuple := by
  set L : Measure (PointMeasure S) :=
    Measure.sum fun n : ℕ ↦ ((ENNReal.expNeg (Λ univ) : ℝ≥0∞) / n.factorial) •
      (Measure.pi fun _ : Fin n ↦ Λ).map PointMeasure.ofTuple with hL
  -- The mixture has the Laplace functional of a Poisson process, which determines the law.
  have hPoisson : IsPoissonRandomMeasure L (fun ξ ↦ (ξ : Measure S)) Λ := by
    refine isPoissonRandomMeasure_of_laplaceFunctional PointMeasure.measurable_toMeasure
      fun f hf ↦ ?_
    have hm : Measurable fun s ↦ (ENNReal.expNeg (f s) : ℝ≥0∞) := by fun_prop
    rw [Measure.laplaceFunctional_def, hL, lintegral_sum_measure,
      ← Λ.tsum_expNeg_mul_lintegral_expNeg_pow hf]
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map
        (Measure.measurable_expNeg_lintegral PointMeasure.measurable_toMeasure hf)
        PointMeasure.measurable_ofTuple]
    simp_rw [expNeg_lintegral_ofTuple hf]
    rw [lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ Λ) (f := fun _ s ↦ ENNReal.expNeg (f s))
      fun _ ↦ hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- The σ-algebra of point measures is induced by the underlying measures.
  have hT := PointMeasure.measurable_toMeasure (S := S)
  refine Measure.map_injective_of_comap PointMeasure.measurableSpace_eq_comap ?_
  rw [Measure.map_map hT h.measurable]
  exact (IsPoissonRandomMeasure.identDistrib h hPoisson).map_eq

end TauCeti.Probability
