/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Countable
public import TauCeti.Probability.RandomWalk.Group.Basic

/-!
# Step measures and mass functions

For a walk on a countable discrete monoid, taking singleton masses intertwines convolution
of σ-finite measures with discrete convolution of real functions. Thus the same walk can be
studied using the measure-valued convolution powers of its step law for entropy and the
function-valued powers `TauCeti.convPow` for return probabilities.
-/

public section

open TauCeti

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableSingletonClass M] [Countable M]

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
