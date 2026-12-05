/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom

/-!
# Coproducts of orthogonal non-unital ⋆-algebra homomorphisms

Two non-unital ⋆-algebra homomorphisms `φ : A → B` and `ψ : A' → B` are orthogonal when
`φ a * ψ b = 0` for all `a, b`. Since they preserve the star, this forces `ψ b * φ a = 0` as well,
so `(a, b) ↦ φ a + ψ b` is multiplicative: it is a non-unital ⋆-algebra homomorphism `A × A' → B`,
which restricts to `φ` and `ψ` on the two factors.

## Main definitions

* `NonUnitalStarAlgHom.orthogonalCoprod φ ψ h`: the homomorphism `(a, b) ↦ φ a + ψ b` on `A × A'`.

## Main statements

* `NonUnitalStarAlgHom.mul_eq_zero_swap`: orthogonality is symmetric.
* `NonUnitalStarAlgHom.orthogonalCoprod_comp_inl`, `NonUnitalStarAlgHom.orthogonalCoprod_comp_inr`:
  the orthogonal coproduct restricts to `φ` and `ψ` on the factors.
-/

public section

namespace NonUnitalStarAlgHom

variable {R A A' B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
  [NonUnitalNonAssocSemiring A'] [DistribMulAction R A']
  [NonUnitalNonAssocSemiring B] [DistribMulAction R B] [StarRing B]

section Star

variable [Star A] [Star A']

/-- If `φ a * ψ b = 0` for all `a, b`, then also `ψ b * φ a = 0`. -/
theorem mul_eq_zero_swap {φ : A →⋆ₙₐ[R] B} {ψ : A' →⋆ₙₐ[R] B} (hφψ : ∀ a b, φ a * ψ b = 0)
    (a : A) (b : A') :
    ψ b * φ a = 0 :=
  star_eq_zero.mp <| by rw [star_mul, ← map_star, ← map_star, hφψ]

/-- The non-unital ⋆-algebra homomorphism `(a, b) ↦ φ a + ψ b` of `A × A'`, for `φ` and `ψ` with
`φ a * ψ b = 0` for all `a, b`. -/
def orthogonalCoprod (φ : A →⋆ₙₐ[R] B) (ψ : A' →⋆ₙₐ[R] B) (hφψ : ∀ a b, φ a * ψ b = 0) :
    A × A' →⋆ₙₐ[R] B where
  toFun p := φ p.1 + ψ p.2
  map_smul' c p := by simp [smul_add]
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_add_add_comm]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, add_mul, mul_add, hφψ,
      mul_eq_zero_swap hφψ, add_zero, zero_add]
  map_star' p := by
    simp only [Prod.fst_star, Prod.snd_star, star_add, map_star]

@[simp]
theorem orthogonalCoprod_apply (φ : A →⋆ₙₐ[R] B) (ψ : A' →⋆ₙₐ[R] B) (hφψ : ∀ a b, φ a * ψ b = 0)
    (p : A × A') :
    orthogonalCoprod φ ψ hφψ p = φ p.1 + ψ p.2 :=
  (rfl)

end Star

section InlInr

variable [StarAddMonoid A] [StarAddMonoid A']

/-- The orthogonal coproduct of `φ` and `ψ` restricts to `φ` on the first factor. -/
@[simp]
theorem orthogonalCoprod_comp_inl (φ : A →⋆ₙₐ[R] B) (ψ : A' →⋆ₙₐ[R] B)
    (hφψ : ∀ a b, φ a * ψ b = 0) : (orthogonalCoprod φ ψ hφψ).comp (inl R A A') = φ := by
  ext
  simp

/-- The orthogonal coproduct of `φ` and `ψ` restricts to `ψ` on the second factor. -/
@[simp]
theorem orthogonalCoprod_comp_inr (φ : A →⋆ₙₐ[R] B) (ψ : A' →⋆ₙₐ[R] B)
    (hφψ : ∀ a b, φ a * ψ b = 0) : (orthogonalCoprod φ ψ hφψ).comp (inr R A A') = ψ := by
  ext
  simp

end InlInr

end NonUnitalStarAlgHom
