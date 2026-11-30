/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Real and imaginary parts of smooth complex functions on manifolds

The real and imaginary parts of a `C^n` complex-valued function on a manifold are `C^n`, since
they are obtained by composing with the continuous real-linear maps `Complex.reCLM` and
`Complex.imCLM`.

## Main results

* `ContMDiff.re`, `ContMDiff.im`: the real and imaginary parts of a `C^n` function `M → ℂ` are
  `C^n`.
-/

public section

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The real part of a `C^n` complex function is `C^n`. -/
theorem ContMDiff.re {n : ℕ∞ω} {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) n u) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ (u y).re) :=
  Complex.reCLM.contDiff.contMDiff.comp hu

/-- The imaginary part of a `C^n` complex function is `C^n`. -/
theorem ContMDiff.im {n : ℕ∞ω} {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) n u) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ (u y).im) :=
  Complex.imCLM.contDiff.contMDiff.comp hu
