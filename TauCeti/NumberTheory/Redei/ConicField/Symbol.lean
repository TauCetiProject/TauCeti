/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.Redei.ConicField.Basic

/-!
# Conic fields and the conic symbol

A conic field of `(a, b)` (`TauCeti.IsConicFieldOf`) is attached to a nonzero point of the conic
`x² - a y² - b z² = 0`. This file relates conic fields to the symbol `TauCeti.conicSymbol`, which is
`1` exactly when the affine conic `a x² + b y² = 1` has a point.

## Main results

* `TauCeti.IsConicFieldOf.conicSymbol_eq_one`: over any field with `2 ≠ 0`, the conic of `(a, b)`
  has a point as soon as `(a, b)` has a conic field, for `a, b ≠ 0`. Conversely, every nonzero point
  of `x² - a y² - b z² = 0` has a conic field, by `TauCeti.exists_isConicFieldOf`.
-/

public section

namespace TauCeti

/-- If a pair `(a, b)` of nonzero elements of a field with `2 ≠ 0` has a conic field, then the conic
`a x² + b y² = 1` has a point. -/
theorem IsConicFieldOf.conicSymbol_eq_one {K F : Type*} [Field K] [NeZero (2 : K)] [Field F]
    [Algebra K F] {a b x y z : K} (h : IsConicFieldOf a b x y z F) (ha : a ≠ 0) (hb : b ≠ 0) :
    conicSymbol K a b = 1 := by
  obtain ⟨hne, hpt, -⟩ := isConicFieldOf_iff.mp h
  by_cases hz : z = 0
  · -- `x² = a y²` with `x ≠ 0`, so `(y / x, 0)` is a point.
    subst hz
    have hx : x ≠ 0 := by
      rintro rfl
      have hy : y = 0 := by simpa [ha] using hpt
      exact hne (by simp [hy])
    refine (conicSymbol_eq_one_iff a b).mpr ⟨y / x, 0, ?_⟩
    field_simp
    linear_combination -hpt
  · rw [conicSymbol_eq_one_iff_exists_eq_sq_sub_mul_sq two_ne_zero _ hb]
    refine ⟨x / z, y / z, ?_⟩
    field_simp
    linear_combination -hpt

end TauCeti
