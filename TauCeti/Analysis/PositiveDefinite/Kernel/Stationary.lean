/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic

/-!
# Stationary kernels

A *stationary kernel* on a type with subtraction is a kernel of the form `(x, y) ↦ C₀ (x - y)`
(`TauCeti.stationaryKernel`), where `C₀` is the covariance function. On an additive group it is
invariant under the simultaneous translation of both points.

## Main declarations

* `TauCeti.stationaryKernel`: the kernel `(x, y) ↦ C₀ (x - y)`, with `stationaryKernel_apply`
  and the translation invariance `stationaryKernel_add_add`.
-/

public section

namespace TauCeti

variable {G 𝕜 : Type*}

/-- The **stationary kernel** `(x, y) ↦ C₀ (x - y)` of a function `C₀` on a type with
subtraction; `C₀` is its covariance function. -/
def stationaryKernel [Sub G] (C₀ : G → 𝕜) (x y : G) : 𝕜 :=
  C₀ (x - y)

/-- The stationary kernel of `C₀` at `(x, y)` is `C₀ (x - y)`. -/
@[simp]
theorem stationaryKernel_apply [Sub G] (C₀ : G → 𝕜) (x y : G) :
    stationaryKernel C₀ x y = C₀ (x - y) :=
  (rfl)

/-- A stationary kernel is invariant under the translation of both points by the same `t`. -/
theorem stationaryKernel_add_add [AddGroup G] (C₀ : G → 𝕜) (x y t : G) :
    stationaryKernel C₀ (x + t) (y + t) = stationaryKernel C₀ x y := by
  rw [stationaryKernel_apply, stationaryKernel_apply, add_sub_add_right_eq_sub]

end TauCeti
