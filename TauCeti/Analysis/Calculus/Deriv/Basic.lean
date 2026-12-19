/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Derivatives of functions of one variable

For a function `f : 𝕜 → F`, the total derivative `fderiv 𝕜 f x` is
`toSpanSingleton 𝕜 (deriv f x)`, so it vanishes exactly when `deriv f x` does.

A function agreeing on `[a, b]`, with `a < b`, with a function differentiable at an endpoint
has the corresponding one-sided derivative there.

## Main results

* `TauCeti.fderiv_eq_zero_iff_deriv_eq_zero`: `fderiv 𝕜 f x = 0` if and only if `deriv f x = 0`.
* `TauCeti.hasDerivWithinAt_Ici_of_eqOn_Icc`, `TauCeti.hasDerivWithinAt_Iic_of_eqOn_Icc`: the
  right derivative at `a` and the left derivative at `b` of a function agreeing on `[a, b]` with
  a differentiable one, when `a < b`.
-/

public section

namespace TauCeti

/-- The total derivative of a function of one variable vanishes exactly when its derivative does,
since `fderiv 𝕜 f x` is `toSpanSingleton 𝕜 (deriv f x)`. -/
theorem fderiv_eq_zero_iff_deriv_eq_zero {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {x : 𝕜} :
    fderiv 𝕜 f x = 0 ↔ deriv f x = 0 := by
  rw [← toSpanSingleton_deriv, ← ContinuousLinearMap.toSpanSingleton_zero,
    ContinuousLinearMap.toSpanSingleton_inj]

open Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F} {a b : ℝ}

/-- For `a < b`, a function agreeing on `[a, b]` with a function `g` differentiable at `a` has
the right derivative `deriv g a` at `a`. -/
theorem hasDerivWithinAt_Ici_of_eqOn_Icc (hab : a < b) (hg : DifferentiableAt ℝ g a)
    (h : EqOn g f (Icc a b)) : HasDerivWithinAt f (deriv g a) (Ici a) a :=
  ((hg.hasDerivAt.hasDerivWithinAt (s := Icc a b)).congr (fun _ hx ↦ (h hx).symm)
    (h (left_mem_Icc.2 hab.le)).symm).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)

/-- For `a < b`, a function agreeing on `[a, b]` with a function `g` differentiable at `b` has
the left derivative `deriv g b` at `b`. -/
theorem hasDerivWithinAt_Iic_of_eqOn_Icc (hab : a < b) (hg : DifferentiableAt ℝ g b)
    (h : EqOn g f (Icc a b)) : HasDerivWithinAt f (deriv g b) (Iic b) b :=
  ((hg.hasDerivAt.hasDerivWithinAt (s := Icc a b)).congr (fun _ hx ↦ (h hx).symm)
    (h (right_mem_Icc.2 hab.le)).symm).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)

end TauCeti
