/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.BalancedProjection.Basic
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Algebra.Star.StarAlgHom
import TauCeti.Algebra.Algebra.Prod

/-!
# The character pair of the balanced projection algebra

For the balanced relations of Freyd et al., *A new polynomial invariant of knots and links*,
p. 245, the two constant characters give a surjection onto `R × R` at every parameter.
An algebra representation sending all generators to a single self-adjoint element factors
uniquely through this pair by a unital ⋆-homomorphism.
-/

public section

noncomputable section

namespace TauCeti.BalancedProjectionAlgebra

variable {R : Type*} [CommRing R] {τ : R}

/-- The joint evaluation at the constant characters with values one and zero. -/
def characterPair (τ : R) : BalancedProjectionAlgebra R τ →ₐ[R] R × R :=
  (character 1 .one).prod (character 0 .zero)

/-- The first coordinate evaluates at one and the second at zero. -/
theorem characterPair_apply (x : BalancedProjectionAlgebra R τ) :
    characterPair τ x = (character 1 .one x, character 0 .zero x) := (rfl)

@[simp]
theorem characterPair_e (i : ℕ) : characterPair τ (e τ i) = (1, 0) := by
  simp [characterPair_apply]

/-- Each pair of values is attained already on the span of a generator and its complement. -/
theorem characterPair_surjective : Function.Surjective (characterPair τ) := by
  rintro ⟨a, b⟩
  refine ⟨a • e τ 0 + b • (1 - e τ 0), ?_⟩
  simp [characterPair_apply]

variable [Star R] {A F : Type*} [Ring A] [StarRing A] [Algebra R A] [StarModule R A]
  [FunLike F (BalancedProjectionAlgebra R τ) A] [AlgHomClass F R (BalancedProjectionAlgebra R τ) A]
  (φ : F)

/-- If all generators have the same self-adjoint image, the representation factors uniquely
through the character pair by a unital ⋆-homomorphism. -/
theorem existsUnique_starAlgHom_characterPair_of_map_e_eq
    (he : ∀ i, φ (e τ i) = φ (e τ 0)) (hφ : IsSelfAdjoint (φ (e τ 0))) :
    ∃! ψ : R × R →⋆ₐ[R] A, ∀ x, ψ (characterPair τ x) = φ x := by
  let f : R × R →ₐ[R] A := (AlgHom.prodEquivIsIdempotentElem A).symm
    ⟨φ (e τ 0), (isIdempotentElem_e 0).map φ⟩
  have happly (z : R × R) :
      f z = z.1 • φ (e τ 0) + z.2 • (1 - φ (e τ 0)) := by
    simp [f, Algebra.smul_def]
  have hcomp (x) : f (characterPair τ x) = φ x := by
    rw [happly, characterPair_apply, map_eq_character_smul_add_character_smul_of_map_e_eq φ he x]
  have hstar (z : R × R) : f (star z) = star (f z) := by
    simp [happly, star_smul, hφ.star_eq]
  refine ⟨{ f with map_star' := hstar }, hcomp, fun ψ hψ ↦ ?_⟩
  exact StarAlgHom.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := characterPair_surjective (τ := τ) z
    exact (hψ x).trans (hcomp x).symm

end TauCeti.BalancedProjectionAlgebra
