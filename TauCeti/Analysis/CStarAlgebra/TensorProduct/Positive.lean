/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positive elementary tensors

For C*-algebras `A` and `B`, unital or not, a star homomorphism out of the algebraic tensor product
`A ⊗[ℂ] B` into a star-ordered ring sends the tensor of two nonnegative elements to a nonnegative
element. No norm on `A ⊗[ℂ] B` is involved.

## Main declarations

* `NonUnitalStarAlgHom.map_tmul_nonneg`: `0 ≤ Φ (a ⊗ b)` for `0 ≤ a` and `0 ≤ b`.
-/

public section

open TensorProduct

namespace NonUnitalStarAlgHom

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NonUnitalRing C] [PartialOrder C]
  [StarRing C] [StarOrderedRing C] [Module ℂ C]

/-- A star homomorphism out of `A ⊗[ℂ] B` sends the tensor of two nonnegative elements to a
nonnegative element. -/
theorem map_tmul_nonneg (Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) {a : A} {b : B} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Φ (a ⊗ₜ b) := by
  obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  rw [← Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.star_tmul, map_mul, map_star]
  exact star_mul_self_nonneg _

end NonUnitalStarAlgHom
