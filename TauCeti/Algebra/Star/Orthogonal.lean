/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Algebra.GroupWithZero.Equiv

/-!
# Transport of star orthogonality

A star multiplicative equivalence preserves and reflects star orthogonality.
-/

public section

/-- A star multiplicative equivalence preserves and reflects star orthogonality. -/
@[simp]
theorem StarMulEquiv.isStarOrtho_map_iff {A B : Type*}
    [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
    (e : A ≃⋆* B) (p q : A) : IsStarOrtho (e p) (e q) ↔ IsStarOrtho p q := by
  simp only [isStarOrtho_iff, ← map_star, ← map_mul, map_eq_zero_iff e e.injective]
