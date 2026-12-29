/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.PointMeasure
public import TauCeti.Probability.PointProcess.Poisson.PointProcess
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# The Poisson process as a random finite configuration

The law of a Poisson point process with finite intensity `Λ` is the mixture, with weights
`e^{-Λ(S)} / n!`, of the images of the product measures `Λⁿ` under `x ↦ ∑ᵢ δ_{xᵢ}`. The finite set
of atoms of `∑ᵢ δ_{xᵢ}` is the configuration `toConfig x` of the tuple. Hence, for a Poisson process
with intensity `μ` restricted to a window `W` of finite measure, the finite set of atoms of the
process has the Poisson reference law `poissonConfigLaw μ W`.

The intensity may have atoms. A point that occurs several times is then a single element of
the finite set of atoms, as it is in `toConfig x`.

## Main statements

* `TauCeti.Probability.IsPoissonPointProcess.map_eq_sum_map_ofTuple`: the law of a Poisson point
  process with finite intensity as a mixture of laws of point measures of tuples.
* `TauCeti.Probability.map_toFinset_of_isPoissonPointProcess`: the finite set of atoms of a Poisson
  point process with intensity `μ.restrict W`, `μ W ≠ ∞`, is measurable and has the law
  `poissonConfigLaw μ W`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, (6.1) and Remark 6.1.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.9 (the Laplace functional of a Poisson process).
-/

public section

open MeasureTheory Set
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S}

/-- The integrand of the Laplace functional at the point measure of a tuple `x` is
`∏ᵢ e^{-f(xᵢ)}`. -/
private theorem expNeg_lintegral_ofTuple {f : S → ℝ≥0∞} (hf : Measurable f) {n : ℕ}
    (x : Fin n → S) :
    (ENNReal.expNeg (∫⁻ s, f s ∂(PointMeasure.ofTuple x : Measure S)) : ℝ≥0∞) =
      ∏ i, (ENNReal.expNeg (f (x i)) : ℝ≥0∞) := by
  rw [PointMeasure.toMeasure_ofTuple, configurationMeasure_def, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ hf]
  rw [ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]

omit [TopologicalSpace S] in
/-- For a finite measure `Λ` and `f ≥ 0`, the Poisson series
`∑ₙ e^{-Λ(S)} / n! (∫ e^{-f} dΛ)ⁿ` is `e^{-∫ (1 - e^{-f}) dΛ}`. -/
private theorem tsum_expNeg_mul_lintegral_expNeg_pow (Λ : Measure S) [IsFiniteMeasure Λ]
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∑' n : ℕ, (ENNReal.expNeg (Λ univ) : ℝ≥0∞) / n.factorial *
        (∫⁻ s, (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ) ^ n =
      ENNReal.expNeg (∫⁻ s, 1 - (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ) := by
  have hle (s : S) : (ENNReal.expNeg (f s) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast ENNReal.expNeg_le_one (f s)
  -- The total mass splits as `∫ (1 - e^{-f}) dΛ + ∫ e^{-f} dΛ`.
  have hsplit : ∫⁻ s, 1 - (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ +
      ∫⁻ s, (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ = Λ univ := by
    rw [← lintegral_add_right _ (by fun_prop), ← lintegral_one]
    exact lintegral_congr fun s ↦ tsub_add_cancel_of_le (hle s)
  have hb : ∫⁻ s, (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top Λ univ) (hsplit ▸ le_add_self)
  rw [← hsplit]
  lift ∫⁻ s, (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ to NNReal using hb with b
  have hone : ∑' n : ℕ, (ENNReal.expNeg b : ℝ≥0∞) * (b : ℝ≥0∞) ^ n / n.factorial = 1 := by
    simpa using ENNReal.tsum_coe_expNeg_mul_pow_div_factorial b 1
  rw [ENNReal.expNeg_add, ENNReal.coe_mul]
  calc _ = ∑' n : ℕ, (ENNReal.expNeg (∫⁻ s, 1 - (ENNReal.expNeg (f s) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) *
        ((ENNReal.expNeg b : ℝ≥0∞) * (b : ℝ≥0∞) ^ n / n.factorial) :=
      tsum_congr fun n ↦ by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [ENNReal.tsum_mul_left, hone, mul_one]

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
      ← tsum_expNeg_mul_lintegral_expNeg_pow Λ hf]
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

/-- **The atoms of a Poisson point process.** Let `N` be a Poisson point process on a σ-compact
standard Borel space, with intensity `μ` restricted to a window `W` of finite measure. Then the
finite set of atoms of `N` is measurable and has the Poisson reference law `poissonConfigLaw μ W`.
-/
theorem map_toFinset_of_isPoissonPointProcess [StandardBorelSpace S] [SigmaCompactSpace S]
    {μ : Measure S} {W : Set S} (hW : μ W ≠ ∞) (hN : IsPoissonPointProcess P N (μ.restrict W)) :
    Measurable (fun ω ↦ (N ω).toFinset) ∧
      P.map (fun ω ↦ (N ω).toFinset) = poissonConfigLaw μ W := by
  have hT := PointMeasure.measurable_toFinset (S := S)
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  refine ⟨hT.comp hN.measurable, ?_⟩
  rw [← Function.comp_def PointMeasure.toFinset, ← Measure.map_map hT hN.measurable,
    hN.map_eq_sum_map_ofTuple, Measure.map_sum hT.aemeasurable, poissonConfigLaw_def]
  congr 1
  funext n
  rw [Measure.map_smul _ hT.aemeasurable, Measure.map_map hT PointMeasure.measurable_ofTuple,
    Measure.restrict_apply_univ]
  simp_rw [Function.comp_def, PointMeasure.toFinset_ofTuple]

end TauCeti.Probability
