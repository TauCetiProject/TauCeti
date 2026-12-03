/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Linear threshold functions

`boolVec` embeds Boolean inputs in the real cube. The depth-one `MLPSpec` specialization
`Neuromanifold.neuron` has scalar affine output `Neuromanifold.neuronOutput`.
`IsLinearThreshold` describes the Boolean functions obtained by testing that output for
strict positivity, and `IsLinearThreshold.iff_exists_weights` expresses this in terms of
a weight vector and bias.
-/

public section

open scoped BigOperators

namespace TauCeti

variable {n : ℕ}

/-- Encode a Boolean input as a real vector, mapping `true` to `1` and `false` to `0`. -/
def boolVec (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then 1 else 0

/-- The `i`-th coordinate of `boolVec x` is the indicator of the bit `x i`. -/
@[simp]
theorem boolVec_apply (x : Fin n → Bool) (i : Fin n) :
    boolVec x i = if x i then 1 else 0 := (rfl)

namespace Neuromanifold

/-- The depth-one `MLPSpec` with `n` inputs, one output, and no hidden layers. -/
abbrev neuron (n : ℕ) : MLPSpec ℝ 1 where
  width := ![n, 1]
  activation := Fin.elim0

/-- The sole coordinate of the realization of `neuron n` with parameters `θ` at input `x`. -/
def neuronOutput (θ : (neuron n).Parameters) (x : Fin n → ℝ) : ℝ :=
  (neuron n).realize θ x (0 : Fin 1)

/-- The single neuron computes a weighted sum of its inputs plus a bias. -/
@[simp]
theorem neuronOutput_eq_sum (θ : (neuron n).Parameters) (x : Fin n → ℝ) :
    neuronOutput θ x = (∑ j : Fin n, (θ 0).1 (0 : Fin 1) j * x j) + (θ 0).2 (0 : Fin 1) := by
  unfold neuronOutput
  exact congrFun ((neuron n).realize_depth_one θ x) (0 : Fin 1)

end Neuromanifold

open Neuromanifold

/-- A Boolean function is linear threshold if a single neuron returns positive output exactly
where the function is `true`; output zero is classified as `false`. -/
def IsLinearThreshold (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ θ : (neuron n).Parameters, ∀ x, f x = decide (0 < neuronOutput θ (boolVec x))

/-- The linear-threshold predicate is witnessed by neuron parameters with the stated output test. -/
theorem IsLinearThreshold.iff_exists_parameters (f : (Fin n → Bool) → Bool) :
    IsLinearThreshold f ↔ ∃ θ : (neuron n).Parameters,
      ∀ x, f x = decide (0 < neuronOutput θ (boolVec x)) := Iff.rfl

/-- A Boolean function is linear threshold exactly when it tests a weighted sum of its
`boolVec` coordinates plus a bias for strict positivity. -/
theorem IsLinearThreshold.iff_exists_weights (f : (Fin n → Bool) → Bool) :
    IsLinearThreshold f ↔ ∃ (w : Fin n → ℝ) (b : ℝ),
      ∀ x, f x = decide (0 < (∑ j, w j * boolVec x j) + b) := by
  rw [IsLinearThreshold.iff_exists_parameters]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨(θ 0).1 (0 : Fin 1), (θ 0).2 (0 : Fin 1), fun x ↦ ?_⟩
    simpa only [neuronOutput_eq_sum] using hθ x
  · rintro ⟨w, b, h⟩
    let θ : (neuron n).Parameters :=
      Fin.cases (Matrix.of (fun _ ↦ w), fun _ ↦ b) (fun i ↦ i.elim0)
    refine ⟨θ, fun x ↦ ?_⟩
    have houtput : neuronOutput θ (boolVec x) = (∑ j, w j * boolVec x j) + b :=
      neuronOutput_eq_sum θ (boolVec x)
    simpa only [houtput] using h x

end TauCeti
