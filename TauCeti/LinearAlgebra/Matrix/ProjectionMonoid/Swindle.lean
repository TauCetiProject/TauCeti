/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.KZero
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The Eilenberg swindle for projection classes

Suppose an endomorphism `φ` of a star semiring decomposes as the orthogonal sum of the identity
and another copy of `φ`, embedded by two isometries. Then `V(φ)(x)` absorbs `x` under addition
for every projection class `x`. Thus the Grothendieck group vanishes even though the projection
monoid need not be cancellative.

The motivating example is countable amplification of bounded operators, splitting off the
first summand. This is the algebraic step of the shift argument in B. Blackadar, *K-Theory
for Operator Algebras*, second edition, Proposition 12.2.1 and Corollary 12.2.3.
-/

public section

open Matrix Algebra

namespace TauCeti

variable {R : Type*} [Semiring R] [StarRing R] {φ : R →⋆ₙ+* R} {s t : R}

/-- If `φ` is the sum of the identity and itself in orthogonal isometric corners, then
`V(φ)(x)` absorbs `x` for every matrix projection class. -/
theorem ProjectionMonoid.add_map_eq_of_isometries (hs : star s * s = 1)
    (ht : star t * t = 1) (hst : star s * t = 0)
    (hφ : ∀ a, φ a = s * a * star s + t * φ a * star t) (x : ProjectionMonoid R) :
    x + map φ x = map φ x := by
  induction x using ProjectionMonoid.ind with
  | mk n p hp =>
    rw [map_mk, ← mk_fromBlocks, mk_eq_mk_iff]
    let S := diagonal (fun _ : Fin n ↦ s)
    let T := diagonal (fun _ : Fin n ↦ t)
    have hts : star t * s = 0 := by simpa using congrArg star hst
    have hw : (fromCols S T)ᴴ * fromCols S T = 1 := by
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
      simp [S, T, diagonal_conjTranspose, Pi.star_def, hs, ht, hst, hts, fromBlocks_one]
    have he : fromCols S T * fromBlocks p 0 0 (p.map φ) * (fromCols S T)ᴴ = p.map φ := by
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext i j
      simpa [S, T, diagonal_conjTranspose, Pi.star_def] using (hφ (p i j)).symm
    have hblock := hp.fromBlocks_zero₁₂_zero₂₁ (hp.matrix_map φ)
    have h := hblock.isMurrayVonNeumannEquivalent_mul_mul_conjTranspose
      (w := fromCols S T) (by rw [hw, Matrix.one_mul])
    rwa [he] at h

/-- **Eilenberg swindle.** A star semiring admitting an endomorphism that absorbs the
identity in orthogonal isometric corners has trivial projection `K₀`. -/
theorem ProjectionKZero.subsingleton_of_isometries (hs : star s * s = 1)
    (ht : star t * t = 1) (hst : star s * t = 0)
    (hφ : ∀ a, φ a = s * a * star s + t * φ a * star t) :
    Subsingleton (ProjectionKZero R) := by
  have hz (x : ProjectionMonoid R) : GrothendieckAddGroup.of x = 0 := by
    rw [← map_zero (GrothendieckAddGroup.of : ProjectionMonoid R →+ ProjectionKZero R),
      GrothendieckAddGroup.of_eq_of_iff]
    exact ⟨ProjectionMonoid.map φ x, by
      rw [zero_add, ProjectionMonoid.add_map_eq_of_isometries hs ht hst hφ]⟩
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨a, b, rfl⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  rw [hz, hz, sub_zero]

end TauCeti
