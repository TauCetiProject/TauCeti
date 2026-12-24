/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.RandomWalk.Group.Basic

/-!
# Step measures and mass functions

For a walk on a countable discrete monoid, taking singleton masses intertwines convolution
of σ-finite measures with discrete convolution of real functions. Thus the same walk can be
studied using the measure-valued convolution powers of its step law for entropy and the
function-valued powers `TauCeti.convPow` for return probabilities.
-/

public section

open DiscreteConvolution TauCeti
open scoped DiscreteConvolution

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M]

/-- The mass function of a convolution of σ-finite measures is the discrete convolution of
their mass functions, with the pairs of factors taken in order. -/
theorem measureReal_mconv_singleton_eq_ringConvolution (μ ν : Measure M)
    [SigmaFinite μ] [SigmaFinite ν] (x : M) :
    (μ ∗ₘ ν).real {x} = ((fun a ↦ μ.real {a}) ⋆ᵣ (fun b ↦ ν.real {b})) x := by
  have hf : (fun ab : M × M ↦ ab.1 * ab.2) ⁻¹' {x} = mulFiber x := by
    ext
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_mulFiber]
  have hsum : (μ.prod ν) (mulFiber x) = ∑' ab : mulFiber x, (μ.prod ν) {ab.val} := by
    simpa using (tsum_measure_preimage_singleton (μ := μ.prod ν) (f := id)
      (Set.to_countable (mulFiber x)) fun y _ ↦ measurableSet_singleton y).symm
  rw [measureReal_def, mconv, map_apply (by fun_prop) (measurableSet_singleton _), hf, hsum,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_singleton_lt_top.ne), ringConvolution_apply]
  refine tsum_congr fun ⟨⟨a, b⟩, _⟩ ↦ ?_
  rw [← Set.singleton_prod_singleton, prod_prod, ENNReal.toReal_mul, measureReal_def,
    measureReal_def]

/-- The time-`n` masses of a walk with step law `μ` are the `n`-th discrete convolution
power of its mass function, including the point mass at the identity at time zero. -/
theorem measureReal_mconvolutionPower_singleton (μ : Measure M) [IsFiniteMeasure μ]
    (n : ℕ) (x : M) :
    (μ.mconvolutionPower n).real {x} = convPow (fun a ↦ μ.real {a}) n x := by
  induction n generalizing x with
  | zero => by_cases hx : x = 1 <;> simp [measureReal_def, hx, eq_comm]
  | succ n ih =>
    rw [mconvolutionPower_succ', measureReal_mconv_singleton_eq_ringConvolution, convPow_succ']
    simp_rw [ih]

end MeasureTheory.Measure
