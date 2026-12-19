/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Convex.FiniteMean

/-!
# The square-root normalization of a centred mean

For a finite real family `a : ι → ℝ` with mean `m = finiteMean ℝ a` and a constant `F`, the
centred mean scaled by `√(card ι)` is the centred sum scaled by `(√(card ι))⁻¹`:
`√(card ι) (m - F) = (√(card ι))⁻¹ ∑ j, (a j - F)`. Both sides are `0` for the empty family.
This is the normalization of the central limit theorem for sample means.

This identity is kept apart from `TauCeti.Analysis.Convex.FiniteMean` so that the finite-mean
file does not depend on the real square root.

## Main results

* `TauCeti.sqrt_mul_finiteMean_sub`: `√(card ι) (m - F) = (√(card ι))⁻¹ ∑ j, (a j - F)`.
-/

public section

namespace TauCeti

/-- The normalized sum of a centred real family equals the square root of its
cardinality times its centred mean. This also holds for the empty family. -/
theorem sqrt_mul_finiteMean_sub {ι : Type*} [Fintype ι] (F : ℝ) (a : ι → ℝ) :
    √(Fintype.card ι) * (finiteMean ℝ a - F) =
      (√(Fintype.card ι))⁻¹ * ∑ j, (a j - F) := by
  rw [finiteMean_eq_inv_smul_sum, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases eq_or_ne (Fintype.card ι) 0 with h | h
  · simp [h]
  rw [← Real.sqrt_div_self]
  field_simp

end TauCeti
