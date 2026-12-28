/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Extending an approximation of a linear map along a Lipschitz map

If `f` approximates the linear map `A` on a set `s` and `r` is a Lipschitz map into `s`, for example
a Lipschitz retraction onto `s`, then `y ↦ f (r y) + A (y - r y)` approximates `A` as well
(`ApproximatesLinearOn.comp_retraction`): the increments of the correction cancel those of the
linear part, so the error is the one of `f` between `r y` and `r y'`. For a retraction this map
extends `f` from `s`.
-/

public section

open Set
open scoped NNReal

/-- If `f` approximates the linear map `A` on `s`, and `r` is Lipschitz on `t` and maps `t` to `s`,
then `y ↦ f (r y) + A (y - r y)` approximates `A` on `t`. -/
theorem ApproximatesLinearOn.comp_retraction {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    {A : E →L[𝕜] F} {s t : Set E} {c K : ℝ≥0} {r : E → E} (hf : ApproximatesLinearOn f A s c)
    (hr : LipschitzOnWith K r t) (hrs : MapsTo r t s) :
    ApproximatesLinearOn (fun y => f (r y) + A (y - r y)) A t (c * K) := fun y hy z hz => by
  calc ‖f (r y) + A (y - r y) - (f (r z) + A (z - r z)) - A (y - z)‖
      = ‖f (r y) - f (r z) - A (r y - r z)‖ := by
        congr 1
        simp only [map_sub]
        abel
    _ ≤ c * ‖r y - r z‖ := hf _ (hrs hy) _ (hrs hz)
    _ ≤ c * (K * ‖y - z‖) := by
        gcongr
        simpa [dist_eq_norm] using hr.dist_le_mul y hy z hz
    _ = (c * K : ℝ≥0) * ‖y - z‖ := by push_cast; ring
