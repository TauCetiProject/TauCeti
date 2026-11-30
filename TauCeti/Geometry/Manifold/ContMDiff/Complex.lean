/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Real and imaginary parts of smooth complex functions on manifolds

The real and imaginary parts of a `C^n` (respectively differentiable) complex-valued function on a
manifold are `C^n` (respectively differentiable), since they are obtained by composing with the
continuous real-linear maps `Complex.reCLM` and `Complex.imCLM`.

## Main results

* `ContMDiffAt.re`, `ContMDiffAt.im`, `ContMDiff.re`, `ContMDiff.im`: the real and imaginary
  parts of a `C^n` function `M → ℂ` are `C^n`.
* `MDifferentiableAt.re`, `MDifferentiableAt.im`, `MDifferentiable.re`, `MDifferentiable.im`: the
  real and imaginary parts of a differentiable function `M → ℂ` are differentiable.
-/

public section

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The real part of a complex function is `C^n` at a point where the function is. -/
theorem ContMDiffAt.re {n : ℕ∞ω} {u : M → ℂ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℂ) n u x) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ (u y).re) x :=
  Complex.reCLM.contDiff.comp_contMDiffAt hu

/-- The imaginary part of a complex function is `C^n` at a point where the function is. -/
theorem ContMDiffAt.im {n : ℕ∞ω} {u : M → ℂ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℂ) n u x) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ (u y).im) x :=
  Complex.imCLM.contDiff.comp_contMDiffAt hu

/-- The real part of a `C^n` complex function is `C^n`. -/
theorem ContMDiff.re {n : ℕ∞ω} {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) n u) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ (u y).re) :=
  fun x ↦ (hu x).re I

/-- The imaginary part of a `C^n` complex function is `C^n`. -/
theorem ContMDiff.im {n : ℕ∞ω} {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) n u) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ (u y).im) :=
  fun x ↦ (hu x).im I

/-- The real part of a complex function is differentiable at a point where the function is. -/
theorem MDifferentiableAt.re {u : M → ℂ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (u y).re) x :=
  Complex.reCLM.differentiable.comp_mdifferentiableAt hu

/-- The imaginary part of a complex function is differentiable at a point where the function
is. -/
theorem MDifferentiableAt.im {u : M → ℂ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, ℂ) u x) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (u y).im) x :=
  Complex.imCLM.differentiable.comp_mdifferentiableAt hu

/-- The real part of a differentiable complex function is differentiable. -/
theorem MDifferentiable.re {u : M → ℂ} (hu : MDifferentiable I 𝓘(ℝ, ℂ) u) :
    MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).re) :=
  fun x ↦ (hu x).re I

/-- The imaginary part of a differentiable complex function is differentiable. -/
theorem MDifferentiable.im {u : M → ℂ} (hu : MDifferentiable I 𝓘(ℝ, ℂ) u) :
    MDifferentiable I 𝓘(ℝ) (fun y ↦ (u y).im) :=
  fun x ↦ (hu x).im I
