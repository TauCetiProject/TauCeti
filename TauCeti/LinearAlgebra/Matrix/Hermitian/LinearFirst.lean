/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hermitian.RepresentationCount
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Algebra.Star.Pi
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Hermitian representation counts in the linear-first convention

The special homomorphism pairing of Li and Zhang is linear in its first argument. With
columns for the images of basis vectors, its representation equation is `Xᵀ G conj(X) = B`,
whereas `Matrix.hermitianRepresentationCount` counts solutions of `Xᴴ G X = B`.
Swapping the slots transposes both Gram matrices and leaves the representing map alone.
Keeping the matrices and changing the equation instead conjugates the representing matrix.

* `Matrix.hermitianRepresentationCount_transpose` and `Matrix.hermitianEmbeddingCount_transpose`
  show that simultaneous transposition preserves both counts.
* `LinearMap.transpose_toMatrix_mul_toMatrix₂_mul_map_star_eq_iff` tests preservation of
  linear-first forms on the actual matrix of the map.
* `LinearMap.hermitianRepresentationCount_toMatrix₂_linearFirst` identifies the existing
  count on the original Gram matrices with the number of form-preserving linear maps.
  The embedding version counts just the injective maps.

These comparisons apply over finite quotient rings with involution, before normalizing the
counts for local densities. No nondegeneracy or symmetry is required, so reduction may make
both forms degenerate. As in `Matrix.hermitianRepresentationCount`, infinite sets count as zero.

## References

* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*,
  arXiv:1908.01701v3, §§1.7, 2.2 and 3.1.
-/

public section

variable {R m n : Type*} [Fintype m]

namespace Matrix

variable [CommSemiring R] [StarRing R]

/-- Interchanging the two arguments in both forms preserves the representation count. -/
@[simp]
theorem hermitianRepresentationCount_transpose (G : Matrix m m R) (B : Matrix n n R) :
    hermitianRepresentationCount Gᵀ Bᵀ = hermitianRepresentationCount G B := by
  rw [hermitianRepresentationCount_def, hermitianRepresentationCount_def]
  symm
  exact Nat.card_congr ((map_involutive star_involutive).toPerm _ |>.subtypeEquiv fun X ↦
    (X.conjTranspose_map_star_mul_transpose_mul_map_star_eq_iff G B).symm)

/-- Interchanging the two arguments in both forms preserves the embedding count, including
when a form-preserving map need not be injective. -/
@[simp]
theorem hermitianEmbeddingCount_transpose [Fintype n] (G : Matrix m m R) (B : Matrix n n R) :
    hermitianEmbeddingCount Gᵀ Bᵀ = hermitianEmbeddingCount G B := by
  rw [hermitianEmbeddingCount_def, hermitianEmbeddingCount_def]
  symm
  apply Nat.card_congr
  refine ((map_involutive star_involutive).toPerm _).subtypeEquiv fun X ↦
    and_congr (X.conjTranspose_map_star_mul_transpose_mul_map_star_eq_iff G B).symm ?_
  have h : (X.map star).mulVecLin ∘ star = star ∘ X.mulVecLin := by
    funext x
    simp only [Function.comp_apply, mulVecLin_apply, ← conjTranspose_transpose,
      mulVec_transpose, star_mulVec]
  rw [Function.Involutive.coe_toPerm]
  rw [← Function.Injective.of_comp_iff' (X.map star).mulVecLin star_involutive.bijective,
    h, star_injective.of_comp_iff]

end Matrix

open Matrix Module

namespace LinearMap

variable [CommSemiring R] [StarRing R] {V W : Type*} [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [Fintype n] [DecidableEq n] [DecidableEq m]

/-- The representation count on conjugate-first Gram matrices counts all linear maps
preserving the forms. -/
theorem hermitianRepresentationCount_toMatrix₂ (G : W →ₗ⋆[R] W →ₗ[R] R)
    (B : V →ₗ⋆[R] V →ₗ[R] R) (b : Basis n R V) (c : Basis m R W) :
    hermitianRepresentationCount (toMatrix₂ c c G) (toMatrix₂ b b B) =
      Nat.card {f : V →ₗ[R] W // ∀ x y, G (f x) (f y) = B x y} := by
  rw [hermitianRepresentationCount_def]
  symm
  exact Nat.card_congr ((toMatrix b c).toEquiv.subtypeEquiv fun f ↦
    (G.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix_eq_iff B b c f).symm)

/-- The embedding count on conjugate-first Gram matrices counts exactly the injective linear
maps preserving the forms. -/
theorem hermitianEmbeddingCount_toMatrix₂ (G : W →ₗ⋆[R] W →ₗ[R] R)
    (B : V →ₗ⋆[R] V →ₗ[R] R) (b : Basis n R V) (c : Basis m R W) :
    hermitianEmbeddingCount (toMatrix₂ c c G) (toMatrix₂ b b B) =
      Nat.card {f : V →ₗ[R] W // (∀ x y, G (f x) (f y) = B x y) ∧ Function.Injective f} := by
  rw [hermitianEmbeddingCount_def]
  symm
  exact Nat.card_congr ((toMatrix b c).toEquiv.subtypeEquiv fun f ↦
    and_congr (G.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix_eq_iff B b c f).symm
      (f.injective_toMatrix_mulVecLin_iff b c).symm)

variable (G : W →ₗ[R] W →ₗ⋆[R] R) (B : V →ₗ[R] V →ₗ⋆[R] R)
  (b : Basis n R V) (c : Basis m R W)

/-- For linear-first forms the transpose is on the left and the entrywise conjugate on the
right of the Gram matrix. -/
theorem transpose_toMatrix_mul_toMatrix₂_mul_map_star_eq_iff (f : V →ₗ[R] W) :
    (toMatrix b c f)ᵀ * toMatrix₂ c c G * (toMatrix b c f).map star = toMatrix₂ b b B ↔
      ∀ x y, G (f x) (f y) = B x y := by
  rw [transpose_mul_mul_map_star_eq_iff, ← toMatrix₂_flip, ← toMatrix₂_flip,
    conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix_eq_iff]
  simp only [flip_apply]
  exact forall_comm

/-- The same representation count works for linear-first Gram matrices. -/
theorem hermitianRepresentationCount_toMatrix₂_linearFirst :
    hermitianRepresentationCount (toMatrix₂ c c G) (toMatrix₂ b b B) =
      Nat.card {f : V →ₗ[R] W // ∀ x y, G (f x) (f y) = B x y} := by
  rw [← hermitianRepresentationCount_transpose, ← toMatrix₂_flip, ← toMatrix₂_flip,
    hermitianRepresentationCount_toMatrix₂]
  simp only [flip_apply]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ forall_comm)

/-- The same embedding count works for linear-first Gram matrices. -/
theorem hermitianEmbeddingCount_toMatrix₂_linearFirst :
    hermitianEmbeddingCount (toMatrix₂ c c G) (toMatrix₂ b b B) =
      Nat.card {f : V →ₗ[R] W // (∀ x y, G (f x) (f y) = B x y) ∧ Function.Injective f} := by
  rw [← hermitianEmbeddingCount_transpose, ← toMatrix₂_flip, ← toMatrix₂_flip,
    hermitianEmbeddingCount_toMatrix₂]
  simp only [flip_apply]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr_left' forall_comm)

end LinearMap
