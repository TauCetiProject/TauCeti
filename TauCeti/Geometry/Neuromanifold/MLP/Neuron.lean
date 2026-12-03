/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Geometry.Neuromanifold.MLP.Composition

/-!
# Single-output neurons

`MLPSpec.neuron` specializes `MLPSpec.linear` to one layer and one output.
`MLPSpec.neuronOutput` reads the sole coordinate of the realization, and
`MLPSpec.neuronParams` packages a weight vector and bias for that realization.
-/

public section

namespace TauCeti.Neuromanifold.MLPSpec

variable {K : Type*} {n : ℕ}

/-- The depth-one `MLPSpec` with `n` inputs, one output, and no hidden layers. -/
abbrev neuron (n : ℕ) : MLPSpec K 1 where
  width := ![n, 1]
  activation := Fin.elim0

/-- The neuron is the linear specification with widths `![n, 1]`. -/
theorem neuron_eq_linear (n : ℕ) : (neuron n : MLPSpec K 1) = linear ![n, 1] := by
  exact MLPSpec.ext (linear_width ![n, 1]).symm (funext fun j ↦ j.elim0)

/-- The sole coordinate of the realization of `neuron n` with parameters `θ` at input `x`. -/
def neuronOutput [NonUnitalNonAssocSemiring K]
    (θ : (neuron n : MLPSpec K 1).Parameters) (x : Fin n → K) : K :=
  (neuron n).realize θ x (0 : Fin 1)

/-- The scalar output of a neuron is coordinate zero of its realization. -/
theorem neuronOutput_eq_realize [NonUnitalNonAssocSemiring K]
    (θ : (neuron n : MLPSpec K 1).Parameters) (x : Fin n → K) :
    neuronOutput θ x = (neuron n).realize θ x (0 : Fin 1) := (rfl)

/-- A neuron's scalar output is coordinate zero of its dense affine layer. -/
theorem neuronOutput_eq_dense [NonUnitalNonAssocSemiring K]
    (θ : (neuron n : MLPSpec K 1).Parameters) (x : Fin n → K) :
    neuronOutput θ x = dense (θ 0) x (0 : Fin 1) := by
  rw [neuronOutput_eq_realize, realize_depth_one_eq_dense]

/-- The single neuron computes a weighted sum of its inputs plus a bias. -/
@[simp]
theorem neuronOutput_eq_sum [NonUnitalNonAssocSemiring K]
    (θ : (neuron n : MLPSpec K 1).Parameters) (x : Fin n → K) :
    neuronOutput θ x = (∑ j : Fin n, (θ 0).1 (0 : Fin 1) j * x j) + (θ 0).2 (0 : Fin 1) := by
  rw [neuronOutput_eq_dense]
  exact dense_apply_apply (θ 0).1 (θ 0).2 x (0 : Fin 1)

/-- Package weights `w` and bias `b` as the parameters of the sole layer of `neuron n`. -/
def neuronParams (w : Fin n → K) (b : K) : (neuron n : MLPSpec K 1).Parameters :=
  Fin.cases (Matrix.of (fun _ ↦ w), fun _ ↦ b) (fun i ↦ i.elim0)

/-- At layer zero, the packaged parameters have constant rows `w` and constant bias `b`. -/
@[simp]
theorem neuronParams_apply_zero (w : Fin n → K) (b : K) :
    neuronParams w b 0 = (Matrix.of (fun _ ↦ w), fun _ ↦ b) := Fin.cases_zero

/-- A neuron with parameters from `w` and `b` computes their affine form. -/
@[simp high]
theorem neuronOutput_neuronParams [NonUnitalNonAssocSemiring K]
    (w : Fin n → K) (b : K) (x : Fin n → K) :
    neuronOutput (neuronParams w b) x = (∑ j, w j * x j) + b := by
  simp only [neuronOutput_eq_sum, neuronParams_apply_zero]
  refine congrArg (· + b) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact congrArg (· * x j) (Matrix.of_apply (fun _ : Fin 1 ↦ w) (0 : Fin 1) j)

end TauCeti.Neuromanifold.MLPSpec
