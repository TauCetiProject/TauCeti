/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
public import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Hyperplane reflections of `ℝ^{m+1} = ℝ × ℝ^m`

Splitting off the first coordinate identifies `ℝ^{m+1}` with `ℝ × ℝ^m`
(`EuclideanSpace.consEquivL`). A hyperplane of `ℝ^{m+1}` with normal `(0, ν)` is the product of
`ℝ` with a hyperplane of `ℝ^m` with normal `ν`, and the reflection in it
(`TauCeti.hyperplaneReflection`) leaves the first coordinate alone.

## Main declarations

* `TauCeti.hyperplaneReflection_consEquivL`: on `ℝ^{m+1} = ℝ × ℝ^m`, the reflection in a
  hyperplane with normal `(0, ν)` is the reflection with normal `ν` in the last `m` coordinates.
-/

public section

namespace TauCeti

/-- On `ℝ^{m+1} = ℝ × ℝ^m`, the reflection in the hyperplane `{y | ⟪y, (0, ν)⟫ = c}` is the
reflection in `{x | ⟪x, ν⟫ = c}` of `ℝ^m`, acting on the last `m` coordinates only. -/
theorem hyperplaneReflection_consEquivL {m : ℕ} (ν : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin m)) :
    hyperplaneReflection (EuclideanSpace.consEquivL ℝ m (0, ν)) c
        (EuclideanSpace.consEquivL ℝ m z) =
      EuclideanSpace.consEquivL ℝ m (z.1, hyperplaneReflection ν c z.2) := by
  have hn : ‖EuclideanSpace.consEquivL ℝ m (0, ν)‖ ^ 2 = ‖ν‖ ^ 2 := by
    simp [EuclideanSpace.norm_consEquivL_sq]
  rw [hyperplaneReflection_apply, hyperplaneReflection_apply,
    EuclideanSpace.inner_consEquivL_zero, hn, ContinuousLinearEquiv.symm_apply_apply, ← map_smul,
    ← map_sub]
  congr 1
  ext <;> simp

end TauCeti
