/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Surjective derivatives of composites

By the chain rule the range of the derivative of `g ∘ f` at `x` lies in the range of the derivative
of `g` at `f x`. So `g` is a submersion at `f x` as soon as its restriction along one map `f`, for
instance to a slice of a product, is a submersion at `x`.

## Main results

* `DifferentiableAt.surjective_fderiv_of_comp`: if `g ∘ f` has surjective derivative at `x`, then
  `g` has surjective derivative at `f x`.
-/

public section

open Function

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousSMul 𝕜 G]
  [T2Space G]

/-- If `g ∘ f` has surjective derivative at `x`, then `g` has surjective derivative at `f x`. -/
theorem DifferentiableAt.surjective_fderiv_of_comp {g : F → G} {f : E → F} {x : E}
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x)
    (h : Surjective (fderiv 𝕜 (g ∘ f) x)) : Surjective (fderiv 𝕜 g (f x)) := by
  rw [(hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv, ContinuousLinearMap.coe_comp] at h
  exact h.of_comp
