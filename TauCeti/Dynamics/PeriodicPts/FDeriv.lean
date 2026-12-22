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

import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint

/-!
# The derivative of the return map along a periodic orbit

Let `q` be a periodic point of a map `φ : E → E`, `φ^[n] q = q`, with `φ` differentiable along the
orbit of `q`. Every point `φ^[i] q` of the orbit is fixed by `φ^[n]`, and `det (1 - d(φ^[n]))` is
the same at every point of the orbit: this is the normed-space form of
`TauCeti.det_id_sub_fixedPointDerivative_apply_iterate`. This is why a periodic orbit, not just a
periodic point, has a well-defined sign `sign det (1 - d(φ^[n]))`. Over `ℝ`, the signs of the `n`
points of an orbit of least period `n` therefore sum to `n` times the sign at one of them, and so
do the signs `sign det (1 - d(φ^[N]))` of the same points for every multiple `N` of `n`, which
the fixed-point indices of the iterates `φ^[N]` near the orbit (its covers) count.

## Main results

* `TauCeti.det_one_sub_fderiv_iterate_iterate_apply`: `det (1 - d(φ^[n]))` is the same at all
  points of a periodic orbit.
* `TauCeti.sum_sign_det_one_sub_fderiv_iterate_orbit`: the signs `sign det (1 - d(φ^[N]))` summed
  over an orbit of least period `n`, for a multiple `N` of `n`.
-/

public section

open Function
open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **`det (1 - d(φ^[n]))` along a periodic orbit.** Let `q` be a point with `φ^[n] q = q` for a
map `φ` differentiable at every point of the orbit of `q`. Then the derivatives of `φ^[n]` at
`φ^[i] q` and at `q` have the same `det (1 - ·)`. This is the normed-space form of
`TauCeti.det_id_sub_fixedPointDerivative_apply_iterate`. -/
theorem det_one_sub_fderiv_iterate_iterate_apply {φ : E → E} {q : E} {n i : ℕ}
    (hq : φ^[n] q = q) (hd : ∀ j, DifferentiableAt 𝕜 φ (φ^[j] q)) :
    (1 - fderiv 𝕜 φ^[n] (φ^[i] q)).det = (1 - fderiv 𝕜 φ^[n] q).det := by
  have h := det_id_sub_fixedPointDerivative_apply_iterate (I := 𝓘(𝕜, E)) (x := q) hq
    (fun m ↦ (hd m).mdifferentiableAt) i
  rw [det_id_sub_fixedPointDerivative_modelSpace, det_id_sub_fixedPointDerivative_modelSpace] at h
  -- `ContinuousLinearMap.det` is the determinant of the underlying linear map, and `1` is `id`.
  simpa [ContinuousLinearMap.det, Module.End.one_eq_id] using h

section Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The signs `sign det (1 - d(φ^[N]))` summed over a periodic orbit.** If `q` has least period
`n` under a map `φ` differentiable along the orbit of `q`, `n` divides `N`, and `Q` is the
derivative of `φ^[N]` at `q`, then the signs `sign det (1 - d(φ^[N]))` at the `n` points of the
orbit sum to `n * sign det (1 - Q)`. -/
theorem sum_sign_det_one_sub_fderiv_iterate_orbit [DecidableEq F] {φ : F → F} {q : F} {n N : ℕ}
    (hm : minimalPeriod φ q = n) (hN : n ∣ N) {Q : F →L[ℝ] F} (hQ : HasFDerivAt φ^[N] Q q)
    (hd : ∀ i, DifferentiableAt ℝ φ (φ^[i] q)) :
    ∑ z ∈ (Finset.range n).image (φ^[·] q), (SignType.sign (1 - fderiv ℝ φ^[N] z).det : ℤ) =
      n * SignType.sign (1 - Q).det := by
  have hq : φ^[N] q = q := (isPeriodicPt_iff_minimalPeriod_dvd.2 (hm ▸ hN)).eq
  rw [Finset.sum_image fun i hi j hj h ↦
      iterate_injOn_Iio_minimalPeriod (f := φ) (x := q) (by simpa [hm] using hi)
        (by simpa [hm] using hj) h,
    Finset.sum_congr rfl fun i _ ↦ by
      rw [det_one_sub_fderiv_iterate_iterate_apply hq hd, hQ.fderiv],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Real

end TauCeti
