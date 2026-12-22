/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The differential of an iterate

For a `C^n` map `f` from a manifold to itself, `n ≠ 0`, the differential of `fᵏ⁺¹` at `x` is the
differential of `fᵏ` at `f x` after that of `f` at `x` (`ContMDiff.mfderiv_iterate_succ_apply`).
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- **The chain rule for iterates.** For a `C^n` map `f`, `n ≠ 0`, the differential of
`fᵏ⁺¹ = fᵏ ∘ f` at `x` is the differential of `fᵏ` at `f x` after that of `f` at `x`. -/
theorem ContMDiff.mfderiv_iterate_succ_apply {f : M → M} (hf : ContMDiff I I n f) (hn : n ≠ 0)
    (k : ℕ) (x : M) (v : TangentSpace I x) :
    mfderiv I I f^[k + 1] x v = mfderiv I I f^[k] (f x) (mfderiv I I f x v) := by
  rw [Function.iterate_succ]
  exact mfderiv_comp_apply x ((hf.iterate k).mdifferentiableAt hn) (hf.mdifferentiableAt hn) v
