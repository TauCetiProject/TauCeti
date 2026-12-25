/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic

/-!
# Adjoints and positivity of exterior powers of linear maps

Let `E` and `F` be finite-dimensional real inner product spaces, and give `⋀[ℝ]^n E` Mathlib's
induced inner product, `⟪v₁ ∧ ⋯ ∧ vₙ, w₁ ∧ ⋯ ∧ wₙ⟫ = det ⟪vⱼ, wᵢ⟫`. For a linear map
`f : E →ₗ[ℝ] F`, the induced map `⋀ⁿ f = exteriorPower.map n f` has adjoint `⋀ⁿ f†`, since both
pair wedges through the same Gram determinant. Consequently `⋀ⁿ` takes symmetric endomorphisms
to symmetric ones and positive endomorphisms to positive ones: if `f = s ∘ s` with `s` the positive
square root of `f`, then `⋀ⁿ f = (⋀ⁿ s)† ∘ ⋀ⁿ s`.

For `n = 2` and `E = ⋀² V` this is the positivity of `R ∧ R` on `⋀² (⋀² V)` for a nonnegative
curvature operator `R`, which makes Böhm and Wilking's sharp square `R#` nonnegative.

## Main results

* `exteriorPower.adjoint_map`: `(⋀ⁿ f)† = ⋀ⁿ f†`.
* `LinearMap.IsSymmetric.exteriorPower_map`: `⋀ⁿ f` is symmetric for symmetric `f`.
* `LinearMap.IsPositive.exteriorPower_map`: `⋀ⁿ f` is positive for positive `f`.

## References

* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*, Ann. of
  Math. (2) 167 (2008), 1079–1097, Section 1.
-/

public section

open scoped RealInnerProductSpace

namespace exteriorPower

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- The adjoint of the map `⋀ⁿ f` induced on exterior powers is the map `⋀ⁿ f†` induced by the
adjoint. -/
@[simp]
theorem adjoint_map (f : E →ₗ[ℝ] F) : (map n f).adjoint = map n f.adjoint :=
  linearMap_ext_inner_ιMulti fun v w ↦ by
    simp [LinearMap.adjoint_inner_left, map_apply_ιMulti, inner_ιMulti_ιMulti, Function.comp_def]

end exteriorPower

namespace LinearMap

open exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : Module.End ℝ E}

/-- The map `⋀ⁿ f` induced on exterior powers by a symmetric endomorphism `f` is symmetric. -/
theorem IsSymmetric.exteriorPower_map (hf : f.IsSymmetric) (n : ℕ) :
    (map n f).IsSymmetric := fun x y ↦ by
  rw [← adjoint_inner_right, adjoint_map, hf.adjoint_eq]

/-- The map `⋀ⁿ f` induced on exterior powers by a positive endomorphism `f` is positive: with
`s` the positive square root of `f`, it is `(⋀ⁿ s)† ∘ ⋀ⁿ s`. -/
theorem IsPositive.exteriorPower_map (hf : f.IsPositive) (n : ℕ) :
    (map n f).IsPositive := by
  have h := isPositive_adjoint_comp_self (map n hf.sqrt)
  rwa [(hf.sqrt_isSymmetric.exteriorPower_map n).adjoint_eq, ← map_comp, hf.sqrt_sq] at h

end LinearMap
