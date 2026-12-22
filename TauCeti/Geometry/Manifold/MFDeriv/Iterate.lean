/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The differential of an iterate

For a differentiable map `f` from a manifold to itself, every iterate `fᵏ` is differentiable
(`MDifferentiable.iterate`), and the differential of `fᵏ⁺¹` at `x` is the differential of `fᵏ` at
`f x` after that of `f` at `x` (`MDifferentiable.mfderiv_iterate_succ_apply`).
-/

public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → M}

/-- Every iterate of a differentiable self-map of a manifold is differentiable. -/
protected theorem MDifferentiable.iterate (hf : MDifferentiable I I f) (k : ℕ) :
    MDifferentiable I I f^[k] := by
  induction k with
  | zero => exact mdifferentiable_id
  | succ k ih => rw [Function.iterate_succ]; exact ih.comp hf

/-- **The chain rule for iterates.** For a differentiable map `f`, the differential of
`fᵏ⁺¹ = fᵏ ∘ f` at `x` is the differential of `fᵏ` at `f x` after that of `f` at `x`. -/
theorem MDifferentiable.mfderiv_iterate_succ_apply (hf : MDifferentiable I I f) (k : ℕ) (x : M)
    (v : TangentSpace I x) :
    mfderiv I I f^[k + 1] x v = mfderiv I I f^[k] (f x) (mfderiv I I f x v) := by
  rw [Function.iterate_succ]
  exact mfderiv_comp_apply x (hf.iterate k (f x)) (hf x) v
