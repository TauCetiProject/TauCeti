/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Derivatives of rescaled profiles `s ↦ c • f (s / c)` and affine reparametrizations

Rescaling a profile `f` by a nonzero factor `c` in both the variable and the value,
`s ↦ c • f (s / c)`, does not change its derivative: the derivative at `x` is the derivative of `f`
at `x / c` (`HasDerivAt.const_smul_comp_div_const`). This is how a profile of fixed slope at `0` is
squeezed into a thin collar `|s| ≤ c` without changing that slope.

Along an affine reparametrization `s ↦ f (a + b * s)` the derivative is multiplied by `b`
(`HasDerivAt.comp_const_add_mul`).
-/

public section

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The rescaled profile `s ↦ c • f (s / c)` has at `x` the derivative of `f` at `x / c`. -/
theorem HasDerivAt.const_smul_comp_div_const {f : 𝕜 → F} {f' : F} {x c : 𝕜}
    (hf : HasDerivAt f f' (x / c)) (hc : c ≠ 0) : HasDerivAt (fun s ↦ c • f (s / c)) f' x := by
  have h := (hf.scomp x ((hasDerivAt_id x).div_const c)).const_smul c
  rwa [smul_smul, mul_one_div_cancel hc, one_smul] at h

/-- The derivative of `s ↦ f (a + b * s)` at `x` is `b` times the derivative of `f` at
`a + b * x`. -/
theorem HasDerivAt.comp_const_add_mul {f : 𝕜 → F} {f' : F} {a b x : 𝕜}
    (hf : HasDerivAt f f' (a + b * x)) : HasDerivAt (fun s ↦ f (a + b * s)) (b • f') x := by
  simpa [Function.comp_def] using hf.scomp x (((hasDerivAt_id x).const_mul b).const_add a)
