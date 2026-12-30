/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# The central limit theorem for the coordinates of an infinite product

Let `ν` be a probability measure and `f` a real function with `∫ f² dν < ∞`. The coordinates `ω i`
of the infinite product of copies of `ν` are independent of law `ν`, so the central limit theorem
applies to the sums `f (ω 0) + ⋯ + f (ω (n - 1))`. The case of a law `ν` on `ℕ` and `f k = k` is
that of sums of independent natural numbers of law `ν`.

## Main results

* `MeasureTheory.MemLp.tendstoInDistribution_sum_comp_eval_infinitePi`: the central limit theorem
  for `f (ω 0) + ⋯ + f (ω (n - 1))`.
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace MeasureTheory

/-- **The central limit theorem for a function of the coordinates of an infinite product.** Let `ν`
be a probability measure, let `f` be a real function with finite second moment, of mean `m` and
variance `σ²` under `ν`, and let `ω i` be independent of law `ν`. Then
`(f (ω 0) + ⋯ + f (ω (n - 1)) - n m) / √n` converges in distribution to `N(0, σ²)`, the point mass
at `0` if `σ² = 0`. -/
theorem MemLp.tendstoInDistribution_sum_comp_eval_infinitePi {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {f : E → ℝ} (hf : MemLp f 2 ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) ↦
        (∑ i ∈ Finset.range n, f (ω i) - n * ∫ x, f x ∂ν) / √(n : ℝ)) atTop id
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ ν) (gaussianReal 0 Var[f; ν].toNNReal) := by
  have hpres (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hindep : iIndepFun (fun i (ω : ℕ → E) ↦ f (ω i)) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp₀ (fun _ ↦ f)
      (fun i ↦ (hpres i).aemeasurable)
      fun i ↦ by simpa only [(hpres i).map_eq] using hf.aestronglyMeasurable.aemeasurable
  have hident (i : ℕ) : IdentDistrib (fun ω : ℕ → E ↦ f (ω i)) (fun ω ↦ f (ω 0))
      (Measure.infinitePi fun _ : ℕ ↦ ν) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    (ν.identDistrib_eval_infinitePi i 0).comp_of_aemeasurable
      (by simpa only [(hpres i).map_eq] using hf.aestronglyMeasurable.aemeasurable)
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id
    (hf.comp_measurePreserving (hpres 0)) hindep hident
  have hmean : ∫ ω : ℕ → E, f (ω 0) ∂Measure.infinitePi (fun _ : ℕ ↦ ν) = ∫ x, f x ∂ν :=
    (hpres 0).hasLaw.integral_comp hf.aestronglyMeasurable
  simpa only [hmean, (hpres 0).variance_fun_comp hf.aestronglyMeasurable.aemeasurable,
    ← div_eq_inv_mul] using h

end MeasureTheory
