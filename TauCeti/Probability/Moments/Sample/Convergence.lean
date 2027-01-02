/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.IdentDistrib.Basic
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.StrongLaw

/-!
# Convergence in probability on finite product spaces

For independent observations with a common law, sample means of an integrable Banach-valued
statistic converge in probability to its Bochner integral. For centered square-integrable
Hilbert-valued observations, the sums divided by the square root of the sample size are bounded
in probability.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

/-- **The weak law of large numbers for samples of size `n`.** If the Banach-valued statistic
`s` is integrable for the probability measure `P`, then the sample means `n⁻¹ ∑ᵢ s(xᵢ)` over `n`
independent observations from `P` converge in probability to `∫ s dP`. -/
theorem _root_.MeasureTheory.Integrable.tendstoInProbability_inv_smul_sum_pi
    {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {s : X → G} (hs : Integrable s P) :
    TendstoInProbability (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, s (x i)) atTop (∫ x, s x ∂P) := by
  borelize G
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    Probability.tendsto_measure_le_dist_of_hasLaw_pi_of_ae_tendsto_infinitePi
      (μ := fun _ : ℕ ↦ P) (ι := fun n ↦ Fin n) (f := fun _ ↦ Fin.val)
      (F := fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, s (x i)) (fun _ ↦ Fin.val_injective)
      (fun _ ↦ HasLaw.id) (fun n ↦ ?_) ?_ hε
  · simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin] using
      ((memLp_one_iff_integrable.2 hs).finiteMean_pi (ι := Fin n)).aestronglyMeasurable.aemeasurable
  · filter_upwards [Probability.strong_law_ae_infinitePi P hs] with ω hω
    simpa only [Fin.sum_univ_eq_sum_range fun i ↦ s (ω i)] using hω

/-- **Normalized sums are bounded in probability.** If the statistic `s` is square integrable for
the probability measure `P`, with values in a Hilbert space and `∫ s dP = 0`, then the sums
`n^{-1/2} ∑ᵢ s(xᵢ)` over `n` independent observations from `P` are bounded in probability. -/
theorem _root_.MeasureTheory.MemLp.isBoundedInProbabilityAlong_inv_sqrt_smul_sum_pi
    {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {s : X → F} (hs : MemLp s 2 P)
    (hs0 : ∫ x, s x ∂P = 0) :
    IsBoundedInProbabilityAlong (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (√n)⁻¹ • ∑ i, s (x i)) atTop := by
  borelize F
  refine isBoundedInProbabilityAlong_of_eLpNorm_le (p := 1)
    (C := ENNReal.ofReal √(∫ x, ‖s x‖ ^ 2 ∂P)) one_ne_zero ENNReal.one_ne_top
    ENNReal.ofReal_ne_top ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hmp (i : Fin n) := measurePreserving_eval (fun _ : Fin n ↦ P) i
  have hmem (i : Fin n) : MemLp (fun x : Fin n → X ↦ s (x i)) 2 (Measure.pi fun _ ↦ P) :=
    hs.comp_measurePreserving (hmp i)
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → X) ↦ s (x i)) (Measure.pi fun _ ↦ P) :=
    iIndepFun_pi (X := fun _ ↦ s) fun _ ↦ hs.aestronglyMeasurable.aemeasurable
  have hsum := integral_norm_sum_le_of_pairwise_indepFun (s := Finset.univ)
    (v := ∫ x, ‖s x‖ ^ 2 ∂P) (fun i _ ↦ hmem i)
    (fun i _ ↦ by rw [integral_comp_eval (μ := fun _ : Fin n ↦ P) hs.aestronglyMeasurable, hs0])
    (fun i _ j _ hij ↦ hind.indepFun hij)
    (fun i _ ↦ (integral_comp_eval (μ := fun _ : Fin n ↦ P) (f := fun y ↦ ‖s y‖ ^ 2)
      (hs.aestronglyMeasurable.norm.pow 2)).le)
  have hint : Integrable (fun x : Fin n → X ↦ (√n)⁻¹ • ∑ i, s (x i)) (Measure.pi fun _ ↦ P) :=
    (integrable_finsetSum _ fun i _ ↦ (hmem i).integrable one_le_two).smul _
  rw [hint.eLpNorm_one_eq_ofReal_integral_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  simp only [norm_smul, norm_inv, Real.norm_of_nonneg hn'.le]
  rw [integral_const_mul, inv_mul_le_iff₀ hn', ← Real.sqrt_mul (Nat.cast_nonneg n)]
  simpa only [Finset.card_univ, Fintype.card_fin] using hsum

end TauCeti
