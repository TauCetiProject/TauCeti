/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.CStarAlgebra.Hom

/-!
# Square roots in C⋆-algebras

The square root `CFC.sqrt a` in a C⋆-algebra is self-adjoint (`CFC.star_sqrt`), is a contraction for
a positive contraction `a` (`CFC.norm_sqrt_le_one`), and is preserved by `⋆`-homomorphisms
(`CFC.map_sqrt`).
-/

public section

namespace CFC

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The square root is self-adjoint. -/
@[simp]
theorem star_sqrt (a : A) : star (sqrt a) = sqrt a :=
  (sqrt_nonneg a).isSelfAdjoint.star_eq

/-- The square root of a positive contraction is a contraction. -/
theorem norm_sqrt_le_one {a : A} (ha : 0 ≤ a) (h : ‖a‖ ≤ 1) : ‖sqrt a‖ ≤ 1 := by
  rw [norm_sqrt a ha]
  exact Real.sqrt_le_one.mpr h

/-- A `⋆`-homomorphism of C⋆-algebras preserves square roots of positive elements. -/
theorem map_sqrt {B F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (φ : F) {a : A}
    (ha : 0 ≤ a) : φ (sqrt a) = sqrt (φ a) := by
  refine (sqrt_unique ?_ (map_nonneg φ (sqrt_nonneg a))).symm
  rw [← map_mul, sqrt_mul_sqrt_self a ha]

end CFC
