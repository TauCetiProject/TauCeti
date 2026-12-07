/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The derivative of the return map along a periodic orbit

Let `q` be a periodic point of a map `φ : E → E`, `φ^[n] q = q`, with `φ` differentiable along the
orbit of `q`. Every point `φ^[i] q` of the orbit is fixed by `φ^[n]`, and the derivatives of
`φ^[n]` at these points are conjugate up to the order of the factors: at `q` it is `B A` and at
`φ^[i] q` it is `A B`, for the derivatives `A` of `φ^[i]` at `q` and `B` of `φ^[n - i]` at
`φ^[i] q`. So `det (1 - d(φ^[n]))` is the same at every point of the orbit, by
`det (1 - A B) = det (1 - B A)` (`ContinuousLinearMap.det_one_sub_comp_comm`). This is why a
periodic orbit, not just a periodic point, has a well-defined sign `sign det (1 - d(φ^[n]))`.

## Main results

* `TauCeti.det_one_sub_fderiv_iterate_iterate_apply`: `det (1 - d(φ^[n]))` is the same at all
  points of a periodic orbit.
-/

public section

open Function

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **`det (1 - d(φ^[n]))` along a periodic orbit.** Let `q` be a point with `φ^[n] q = q` for a
map `φ` differentiable at every point of the orbit of `q`. Then for `i ≤ n` the derivatives of
`φ^[n]` at `φ^[i] q` and at `q` have the same `det (1 - ·)`: they are `A B` and `B A` for the
derivatives `A` of `φ^[i]` at `q` and `B` of `φ^[n - i]` at `φ^[i] q`. -/
theorem det_one_sub_fderiv_iterate_iterate_apply {φ : E → E} {q : E} {n i : ℕ}
    (hq : φ^[n] q = q) (hi : i ≤ n) (hd : ∀ j, DifferentiableAt 𝕜 φ (φ^[j] q)) :
    (1 - fderiv 𝕜 φ^[n] (φ^[i] q)).det = (1 - fderiv 𝕜 φ^[n] q).det := by
  have hd₀ : DifferentiableAt 𝕜 φ^[i] q := by
    simpa using differentiableAt_iterate_iterate_apply hd i 0
  have hn : φ^[n - i] (φ^[i] q) = q := by rw [← iterate_add_apply, Nat.sub_add_cancel hi, hq]
  -- At `q`, the derivative is `B A`; at `φ^[i] q`, it is `A B`.
  have h₁ : fderiv 𝕜 φ^[n] q = fderiv 𝕜 φ^[n - i] (φ^[i] q) ∘L fderiv 𝕜 φ^[i] q := by
    rw [← fderiv_comp q (differentiableAt_iterate_iterate_apply hd _ i) hd₀, ← iterate_add,
      Nat.sub_add_cancel hi]
  have h₂ : fderiv 𝕜 φ^[n] (φ^[i] q) =
      fderiv 𝕜 φ^[i] q ∘L fderiv 𝕜 φ^[n - i] (φ^[i] q) := by
    have h : φ^[n] = φ^[i] ∘ φ^[n - i] := by rw [← iterate_add, Nat.add_sub_cancel' hi]
    have hd₁ : DifferentiableAt 𝕜 φ^[i] (φ^[n - i] (φ^[i] q)) := by rw [hn]; exact hd₀
    rw [h, fderiv_comp _ hd₁ (differentiableAt_iterate_iterate_apply hd _ i), hn]
  rw [h₁, h₂, ContinuousLinearMap.det_one_sub_comp_comm]

end TauCeti
