/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The Lie derivative of a map along a vector field

The Lie derivative `(D g) y = g' y (u y)` of a map `g : E → F` along a vector field `u : E → E`
is the Fréchet derivative of `g` applied to the field. The definition is total: where `g` is not
differentiable the value is `0`. It is used for maps between topological vector spaces over a
nontrivially normed field, which is all that `fderiv` needs.

## Main definitions

* `TauCeti.lieDeriv`: the Lie derivative `g' u` of a map along a vector field.

## Main results

* `TauCeti.lieDeriv_zero_left`, `TauCeti.lieDeriv_zero_right`: the Lie derivative of the zero
  map and along the zero field vanish.
-/

public section

namespace TauCeti

noncomputable section

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The Lie derivative `(D g) y = g' y (u y)` of a map `g` along a vector field `u`, with `g'`
the Fréchet derivative. Where `g` is not differentiable the value is `0`. -/
def lieDeriv (g : E → F) (u : E → E) (y : E) : F := fderiv 𝕜 g y (u y)

/-- The Lie derivative of `g` along `u` at `y` is `fderiv 𝕜 g y (u y)`. -/
theorem lieDeriv_apply (g : E → F) (u : E → E) (y : E) :
    lieDeriv 𝕜 g u y = fderiv 𝕜 g y (u y) := (rfl)

/-- The Lie derivative of the zero map vanishes. -/
@[simp]
theorem lieDeriv_zero_left (u : E → E) : lieDeriv 𝕜 (0 : E → F) u = 0 := by
  ext y
  simp [lieDeriv_apply]

/-- The Lie derivative along the zero vector field vanishes. -/
@[simp]
theorem lieDeriv_zero_right (g : E → F) : lieDeriv 𝕜 g (0 : E → E) = 0 := by
  ext y
  simp [lieDeriv_apply]

end

end TauCeti
