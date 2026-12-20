/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.Probability.PointProcess.Poisson.PointProcess
import TauCeti.Probability.Determinantal.GeneratingFunction
import TauCeti.Probability.Distributions.Poisson.GeneratingFunction
import TauCeti.Probability.GeneratingFunction.Multivariate
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.FactorialCountMoment
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.RandomMeasure.CountLaw

/-!
# The Poisson process is determinantal

Let `μ` be a σ-finite measure without atoms. A point process is determinantal with kernel `1{x = y}`
with respect to `μ` if and only if it is a Poisson point process with intensity `μ`
(`TauCeti.isDeterminantal_poisson_iff`). The determinants of this kernel equal `1` at almost every
tuple of points, so the factorial count moments of the determinantal process on pairwise disjoint
bounded windows are the products of the `μ`-measures of the windows. These are the factorial moments
of independent Poisson counts, and they determine the process.

The equivalence does not assume that `μ` is finite on compact sets: if it is not, then no point
process has either property. When `μ` has an atom, a Poisson point process with intensity `μ` is not
determinantal with this kernel: it has at least two points at the atom with positive probability.

## Main results

* `TauCeti.isDeterminantal_poisson_iff`: the determinantal point processes with kernel `1{x = y}`
  are the Poisson point processes.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2020), Example 5.1.6.
-/

public section

open MeasureTheory ProbabilityTheory Set Function TauCeti.Probability
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace S]
  [DecidableEq S] {P : Measure Ω} {μ : Measure S}

/-- The kernel matrices of `1{x = y}` are the identity at almost every tuple of points. -/
private theorem ae_submatrix_ite_eq_eq_one [MeasurableEq S] [SigmaFinite μ] [NullSingletonClass μ]
    (n : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      (Matrix.of fun x y : S ↦ if x = y then (1 : 𝕜) else 0).submatrix x x = 1 := by
  filter_upwards [ae_injective_pi fun _ : Fin n ↦ μ] with x hx
  ext i j
  simp [Matrix.one_apply, hx.eq_iff]

variable [TopologicalSpace S] {N : Ω → PointMeasure S}

/-- **The determinantal point processes with kernel `1{x = y}` are the Poisson processes.** On a
σ-compact R₁ space whose open sets are measurable and whose diagonal is measurable, let `μ` be an
atomless σ-finite measure. A point process is determinantal with kernel `1{x = y}` with respect to
`μ` if and only if it is a Poisson point process with intensity `μ`. -/
theorem isDeterminantal_poisson_iff [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [MeasurableEq S] [SigmaFinite μ] [NullSingletonClass μ] :
    IsDeterminantal P N (fun x y ↦ if x = y then (1 : 𝕜) else 0) μ ↔
      IsPoissonPointProcess P N μ := by
  have hone (n : ℕ) := ae_submatrix_ite_eq_eq_one (𝕜 := 𝕜) (μ := μ) n
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h.measurable, .ite (measurableSet_eq_fun measurable_fst
    measurable_snd) measurable_const measurable_const, fun n ↦ ?_, fun {m n} B c hB hBc hd ↦ ?_⟩⟩
  · -- It suffices to compare the joint laws of the masses of bounded windows `A i` of finite
    -- `μ`-measure with those of the Poisson random measure with intensity `μ`.
    have := h.isProbabilityMeasure
    have hN := PointMeasure.measurable_toMeasure.comp h.measurable
    refine (isPoissonRandomMeasure_iff_hasLaw_poissonLaw hN).2 ⟨hN.aemeasurable, ?_⟩
    rw [← Measure.map_id (μ := μ.poissonLaw)]
    refine Measure.map_eq_of_forall_map_eval_eq_of_measure_lt_top μ hN.aemeasurable aemeasurable_id
      fun m A hA hAc hfin hd ↦ ?_
    have hpi := (Measure.isPoissonRandomMeasure_poissonLaw μ).hasLaw_eval_pi hA hd
    simp only [(hfin _).ne, ↓reduceIte] at hpi
    have hm : Measurable fun ω j ↦ ((N ω).count (A j)).toNat := .of_eval fun j ↦
      (PointMeasure.measurable_comp_toNat_count (hA j) id).comp h.measurable
    -- The counts and the independent Poisson variables have the same generating function.
    suffices hlaw : P.map (fun ω j ↦ ((N ω).count (A j)).toNat) =
        Measure.pi fun j ↦ poissonMeasure (μ (A j)).toNNReal by
      rw [hpi.map_eq, ← Measure.pi_map_pi fun _ ↦ Measurable.of_discrete.aemeasurable]
      exact (PointMeasure.hasLaw_eval_of_hasLaw_toNat_count hAc ⟨hm.aemeasurable, hlaw⟩).map_eq
    refine Measure.ext_of_integral_prod_pow (𝕜 := 𝕜) fun z _ ↦ ?_
    have hint {k : ℕ} (c : Fin k → Fin m) : ∫ x in univ.pi fun p ↦ A (c p), RCLike.re
        ((Matrix.of fun x y : S ↦ if x = y then (1 : 𝕜) else 0).submatrix x x).det
          ∂(Measure.pi fun _ ↦ μ) = ∏ p, μ.real (A (c p)) := by
      rw [setIntegral_congr_ae (g := fun _ ↦ (1 : ℝ)) (.univ_pi fun p ↦ hA (c p))
        ((hone k).mono fun x hx _ ↦ by simp [hx])]
      simp [measureReal_def, ENNReal.toReal_prod]
    have hsum (k : ℕ) : ∑ c : Fin k → Fin m, (∏ p, (z (c p) - 1)) *
        ((∏ p, μ.real (A (c p)) : ℝ) : 𝕜) = (∑ j, (μ.real (A j) : 𝕜) * (z j - 1)) ^ k := by
      simp only [map_prod, ← Finset.prod_mul_distrib, mul_comm (z _ - 1)]
      rw [Finset.sum_pow', Fintype.piFinset_univ]
    rw [integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      h.integral_prod_pow_count_eq_tsum (isAEPSDKernel_iff.2 fun n ↦ (hone n).mono fun x hx ↦
        hx ▸ .one) hA hAc hd (by simpa using fun j ↦ (hfin j).ne) z,
      integral_prod_pow_pi_poissonMeasure, NormedSpace.exp_eq_tsum_div]
    simp only [hint, hsum, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, div_eq_inv_mul]
  · exact (hone n).mono fun x hx ↦ by simp [hx]
  · rw [h.lintegral_factorialCountMoment c hB
      (fun j ↦ (h.measure_lt_top_of_isCompact_closure (hB j) (hBc j)).ne) hd, ← Measure.pi_pi,
      ← setLIntegral_one]
    exact lintegral_congr_ae (ae_restrict_of_ae ((hone n).mono fun x hx ↦ by simp [hx]))

end TauCeti
