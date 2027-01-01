/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
/-! # Complete positivity of bimodule maps and C⋆-conditional expectations

Let `ι : B →⋆ₙₐ[ℂ] A` be a star homomorphism of possibly nonunital C⋆-algebras. A positive linear
map `P : A → B` with `P (a * ι b) = P a * b`, and hence also `P (ι b * a) = b * P a`, is completely
positive: the quadratic form of the matrix `P (M i j)` at a vector `x` over `B` is the value of `P`
at the quadratic form of `M` at `ι ∘ x` (`LinearMap.map_cstarMatrix_nonneg_of_map_mul_right`).

In particular every `CStarConditionalExpectation` `E : A → B` onto `ι : B →⋆ₐ[ℂ] A` is completely
positive (`CompletelyPositiveMapClass (CStarConditionalExpectation ι) A B`), hence preserves
positivity on `CStarMatrix n n A` (Paulsen, Theorem 3.4; Takesaki, *Theory of Operator Algebras I*,
IV.3.4). -/
public section
open scoped CStarAlgebra

/-- A positive linear map `P : A → B` of C⋆-algebras which is a right `B`-module map along a star
homomorphism `ι : B → A` preserves positivity of matrices of every finite size. Being positive, `P`
commutes with the star operation, so it is also a left module map. -/
theorem LinearMap.map_cstarMatrix_nonneg_of_map_mul_right {A B n : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [Fintype n] (P : A →ₗ[ℂ] B) (ι : B →⋆ₙₐ[ℂ] A)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ P a) (hmul : ∀ a b, P (a * ι b) = P a * b) {M : CStarMatrix n n A}
    (hM : 0 ≤ M) : 0 ≤ M.map P := by
  -- `PositiveLinearMap.mk₀ P _` has no coercion lemma in Mathlib; by definition it coerces to `P`.
  have hcoe : ⇑(PositiveLinearMap.mk₀ P hpos) = P := rfl
  have hstar (a : A) : P (star a) = star (P a) := by
    simpa only [hcoe] using map_star (PositiveLinearMap.mk₀ P hpos) a
  have hleft (b : B) (a : A) : P (ι b * a) = b * P a := by
    rw [← star_star (ι b * a), hstar, star_mul, ← map_star ι, hmul, hstar, star_mul, star_star,
      star_star]
  refine CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun x ↦ ?_
  have h := hpos _ (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (ι ∘ x))
  simpa only [CStarMatrix.map_apply, map_sum, Function.comp_apply, ← map_star, hmul, hleft] using h

namespace TauCeti.CStarConditionalExpectation
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : B →⋆ₐ[ℂ] A}
/-- Every C⋆-conditional expectation is completely positive. -/
instance instCompletelyPositiveMapClass :
    CompletelyPositiveMapClass (CStarConditionalExpectation ι) A B where
  map_cstarMatrix_nonneg' E _ _ hM :=
    -- The coercions of `(E : A →ₗ[ℂ] B)` and `ι.toNonUnitalStarAlgHom` are those of `E` and `ι`
    -- (`LinearMap.coe_ofClass`, `StarAlgHom.coe_toNonUnitalStarAlgHom`).
    (E : A →ₗ[ℂ] B).map_cstarMatrix_nonneg_of_map_mul_right ι.toNonUnitalStarAlgHom
      (fun _ ha ↦ map_nonneg E ha) E.map_mul_right hM
end TauCeti.CStarConditionalExpectation
