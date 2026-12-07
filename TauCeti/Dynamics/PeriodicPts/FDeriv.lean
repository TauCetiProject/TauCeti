/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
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
Over `ℝ`, the signs of the `n` points of an orbit of least period `n` therefore sum to `n` times
the sign at one of them.

## Main results

* `TauCeti.det_one_sub_fderiv_iterate_iterate_apply`: `det (1 - d(φ^[n]))` is the same at all
  points of a periodic orbit.
* `TauCeti.sum_sign_det_one_sub_fderiv_iterate_orbit`: the signs `sign det (1 - d(φ^[n]))` summed
  over an orbit of least period `n`.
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

section Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The signs `sign det (1 - d(φ^[n]))` summed over a periodic orbit.** If `q` has least period
`n` under a map `φ` differentiable along the orbit of `q`, and `Q` is the derivative of `φ^[n]` at
`q`, then the signs `sign det (1 - d(φ^[n]))` at the `n` points of the orbit sum to
`n * sign det (1 - Q)`. -/
theorem sum_sign_det_one_sub_fderiv_iterate_orbit [DecidableEq F] {φ : F → F} {q : F} {n : ℕ}
    (hm : minimalPeriod φ q = n) {Q : F →L[ℝ] F} (hQ : HasFDerivAt φ^[n] Q q)
    (hd : ∀ i, DifferentiableAt ℝ φ (φ^[i] q)) :
    ∑ z ∈ (Finset.range n).image (φ^[·] q), (SignType.sign (1 - fderiv ℝ φ^[n] z).det : ℤ) =
      n * SignType.sign (1 - Q).det := by
  have hq : φ^[n] q = q := hm ▸ iterate_minimalPeriod
  rw [Finset.sum_image fun i hi j hj h ↦
      iterate_injOn_Iio_minimalPeriod (f := φ) (x := q) (by simpa [hm] using hi)
        (by simpa [hm] using hj) h,
    Finset.sum_congr rfl fun i hi ↦ by
      rw [det_one_sub_fderiv_iterate_iterate_apply hq (Finset.mem_range.1 hi).le hd, hQ.fderiv],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Real

end TauCeti
