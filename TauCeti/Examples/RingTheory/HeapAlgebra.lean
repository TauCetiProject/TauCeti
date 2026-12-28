/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.RingTheory.HeapAlgebra.Basic

/-!
# Example: a heap algebra without a rational point

The square roots of `-1` form a heap under `heap x y z = -(x * y * z)`. Over `ℝ` the coordinate
algebra is `ℂ`, with co-operation `I ↦ -(I ⊗ I ⊗ I)`. It is a nonzero heap algebra, and it has no
point with values in `ℝ`, so it does not come from a Hopf algebra with a chosen point.
-/

public section

namespace TauCeti

open Complex Algebra.TensorProduct
open scoped TensorProduct

/-- The co-operation `I ↦ -(I ⊗ I ⊗ I)` on `ℂ` over `ℝ`. -/
noncomputable def coheapComplex : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] (ℂ ⊗[ℝ] ℂ) :=
  Complex.lift ⟨(-I) ⊗ₜ[ℝ] (I ⊗ₜ[ℝ] I), by
    rw [tmul_mul_tmul, tmul_mul_tmul, neg_mul_neg, I_mul_I]
    simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, one_def]⟩

/-- The co-operation on the generator `I`. -/
@[simp]
theorem coheapComplex_I : coheapComplex I = (-I) ⊗ₜ[ℝ] (I ⊗ₜ[ℝ] I) := by
  simp [coheapComplex]

/-- `ℂ` is a heap algebra over `ℝ`, the coordinate algebra of the square roots of `-1`. -/
noncomputable example : HeapAlgebra ℝ ℂ where
  coheap := coheapComplex
  coheap_coassoc := by
    ext
    simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  coheap_self_left := by
    ext
    simp [TensorProduct.neg_tmul]
  coheap_self_right := by
    ext
    simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]

/-- This heap algebra has no real point. -/
example : IsEmpty (ℂ →ₐ[ℝ] ℝ) :=
  ⟨fun x ↦ by
    have h : x I * x I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
    nlinarith [mul_self_nonneg (x I)]⟩

end TauCeti
