/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Density of the Fourier monomials for a nonzero period

Mathlib proves that the linear span of the Fourier monomials `AddCircle.fourier n`, `n : ℤ`, is
dense in `C(AddCircle T, ℂ)` when `0 < T` (`AddCircle.span_fourier_closure_eq_top`). This file
proves it for every period `T ≠ 0` (`AddCircle.dense_span_range_fourier`), so that continuous
functions on a circle of negative period can be approximated by trigonometric polynomials as well.
The span is Mathlib's star subalgebra `AddCircle.fourierSubalgebra`, defined for every period, and
`AddCircle.fourier 1` separates points, so this is a case of the Stone–Weierstrass theorem.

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
  have : CompactSpace (AddCircle T) := (homeomorphCircle hT).symm.compactSpace
  have hmem : fourier 1 ∈ fourierSubalgebra (T := T) :=
    Algebra.subset_adjoin (mem_range_self 1)
  -- The monomial `fourier 1` separates points, so the Stone–Weierstrass theorem applies.
  have hsep : (fourierSubalgebra (T := T)).SeparatesPoints := fun x y hxy ↦
    ⟨_, mem_image_of_mem _ hmem, by
      simpa only [fourier_one, ne_eq, Circle.coe_inj] using (injective_toCircle hT).ne hxy⟩
  rw [← fourierSubalgebra_coe, Subalgebra.coe_toSubmodule, StarSubalgebra.coe_toSubalgebra,
    StarSubalgebra.dense_iff_topologicalClosure_eq_top]
  exact ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep

end AddCircle
