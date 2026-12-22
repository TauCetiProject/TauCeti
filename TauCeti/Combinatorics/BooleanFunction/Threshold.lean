/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Neuron

/-!
# Linear threshold functions

`IsLinearThreshold` uses the real 0/1 encoding `bit` from
`TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic` and tests the scalar output of
`MLPSpec.neuron` for strict positivity. The theorem `isLinearThreshold_iff_exists_weights`
expresses the test in terms of a weight vector and a bias.

## References

* R. O’Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, §5.1,
  equation (5.1), for the affine threshold formulation.
-/

public section

open scoped BigOperators

namespace TauCeti

variable {n : ℕ}

open Neuromanifold.MLPSpec

/-- A Boolean function is linear threshold if a single neuron returns positive output exactly
where the function is `true`; output zero is classified as `false`. -/
def IsLinearThreshold (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ θ : (neuron n).Parameters, ∀ x, f x = decide (0 < neuronOutput θ (bit x))

/-- A function is linear threshold exactly when some neuron realizes its strict sign test. -/
theorem isLinearThreshold_iff_exists_neuron (f : (Fin n → Bool) → Bool) :
    IsLinearThreshold f ↔
      ∃ θ : (neuron n).Parameters, ∀ x, f x = decide (0 < neuronOutput θ (bit x)) := (Iff.rfl)

/-- A Boolean function is linear threshold exactly when it tests a weighted sum of its
`bit` coordinates plus a bias for strict positivity. -/
theorem isLinearThreshold_iff_exists_weights (f : (Fin n → Bool) → Bool) :
    IsLinearThreshold f ↔ ∃ (w : Fin n → ℝ) (b : ℝ),
      ∀ x, f x = decide (0 < (∑ j, w j * bit x j) + b) := by
  rw [isLinearThreshold_iff_exists_neuron]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨(θ 0).1 (0 : Fin 1), (θ 0).2 (0 : Fin 1), fun x ↦ ?_⟩
    simpa only [neuronOutput_eq_sum] using hθ x
  · rintro ⟨w, b, h⟩
    exact ⟨neuronParams w b, fun x ↦ by
      simpa only [neuronOutput_eq_sum, neuronParams_apply_zero, Matrix.replicateRow_apply]
        using h x⟩

end TauCeti
