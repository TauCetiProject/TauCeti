/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Topology.ContinuousMap.StoneWeierstrass

/-!
# Density of the Fourier monomials for a nonzero period

Mathlib proves that the linear span of the Fourier monomials `AddCircle.fourier n`, `n : ℤ`, is
dense in `C(AddCircle T, ℂ)` when `0 < T` (`AddCircle.span_fourier_closure_eq_top`). This file
proves it for every period `T ≠ 0` (`AddCircle.dense_span_range_fourier`), so that continuous
functions on a circle of negative period can be approximated by trigonometric polynomials as well.
The monomials are closed under products and conjugation, and `AddCircle.fourier 1` separates points,
so this is a case of the Stone–Weierstrass theorem.

For `T = 0` the statement fails: `AddCircle 0` is a copy of `ℝ` and every monomial is the constant
`1`.
-/

public section

open Set

namespace AddCircle

variable {T : ℝ}

/-- For `T ≠ 0`, the Fourier monomials `AddCircle.fourier n`, `n : ℤ`, have dense linear span in
`C(AddCircle T, ℂ)`. -/
theorem dense_span_range_fourier (hT : T ≠ 0) :
    Dense (Submodule.span ℂ (range (fourier (T := T))) : Set C(AddCircle T, ℂ)) := by
  let S : Submonoid C(AddCircle T, ℂ) :=
    { carrier := range fourier
      one_mem' := ⟨0, ContinuousMap.ext fun _ ↦ fourier_zero⟩
      mul_mem' := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨m + n, ContinuousMap.ext fun _ ↦ fourier_add⟩ }
  have hS : (S : Set C(AddCircle T, ℂ)) = range fourier := rfl
  rw [← hS]
  refine S.dense_span_of_separatesPoints ?_ fun x y hxy ↦ ⟨fourier 1, mem_range_self 1, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨-n, ContinuousMap.ext fun _ ↦ fourier_neg⟩
  · simpa only [fourier_one, ne_eq, Circle.coe_inj] using (injective_toCircle hT).ne hxy

end AddCircle
