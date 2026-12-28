/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The evolution equation `∂ₜu + H(x, ∇u) = 0` as a first-order equation

On a real Hilbert space (a complete real inner product space) `E`, the evolution equation
`∂ₜu + H(x, ∇u) = 0` for `u : ℝ × E → ℝ` is the first-order equation `F(z, u(z), Du(z)) = 0` on
`ℝ × E`, in the sense of `TauCeti.Analysis.PDE.Viscosity.Basic`, given by
`F((t, x), r, P) = P(1, 0) + H(x, p)`, where `p` is the vector representing the spatial part
`P ∘ (v ↦ (0, v))` of the covector `P`. Time comes first in `ℝ × E`.

## Main definitions

* `TauCeti.evolutionEquation H`: the first-order operator of `∂ₜu + H(x, ∇u) = 0`.

## Main statements

* `TauCeti.evolutionEquation_of_comp_inr_eq`: the value of the operator at a covector whose
  spatial part is represented by a given vector.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The evolution equation `∂ₜu + H(x, ∇u) = 0` on `ℝ × E` for a real Hilbert space (complete
real inner product space) `E`, as the first-order operator `F((t, x), r, P) = P(1, 0) + H(x, p)`
where `p` is the vector representing the spatial part of the covector `P`. -/
noncomputable def evolutionEquation (H : E → E → ℝ) : ℝ × E → ℝ → (ℝ × E →L[ℝ] ℝ) → ℝ :=
  fun q _ P ↦ P (1, 0) +
    H q.2 ((InnerProductSpace.toDual ℝ E).symm (P ∘L ContinuousLinearMap.inr ℝ ℝ E))

@[simp]
theorem evolutionEquation_apply (H : E → E → ℝ) (q : ℝ × E) (r : ℝ) (P : ℝ × E →L[ℝ] ℝ) :
    evolutionEquation H q r P = P (1, 0) +
      H q.2 ((InnerProductSpace.toDual ℝ E).symm (P ∘L ContinuousLinearMap.inr ℝ ℝ E)) :=
  (rfl)

/-- If the spatial part of the covector `P` is represented by the vector `p`, the operator of
`∂ₜu + H(x, ∇u) = 0` takes the value `P(1, 0) + H(x, p)` at `P`. -/
theorem evolutionEquation_of_comp_inr_eq {H : E → E → ℝ} {P : ℝ × E →L[ℝ] ℝ} {p : E}
    (hP : P ∘L ContinuousLinearMap.inr ℝ ℝ E = InnerProductSpace.toDual ℝ E p) (q : ℝ × E)
    (r : ℝ) : evolutionEquation H q r P = P (1, 0) + H q.2 p := by
  rw [evolutionEquation_apply, hP, LinearIsometryEquiv.symm_apply_apply]

end TauCeti
