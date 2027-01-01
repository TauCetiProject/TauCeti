/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.BalancedProjection.Collapse
import TauCeti.Algebra.Algebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The universal C⋆-algebra of collapsed balanced projections

Outside the real interval `[0, 1)`, the balanced projection relations of Freyd et al.,
*A new polynomial invariant of knots and links*, p. 245, force the generators in every
C⋆-representation to coincide. The two scalar characters together realize the universal
C⋆-algebra as `ℂ × ℂ`, with generator `(1, 0)`.

The source is the algebraic presentation, so a representation is an algebra homomorphism
sending the generators to self-adjoint idempotents. The factor through the character pair
is a unital ⋆-homomorphism. In particular the maximum of the two absolute character
values is the sharp uniform bound on the norm in all such representations.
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

/-- The character pair itself represents the generators by projections at every parameter. -/
theorem isStarProjection_characterPair_e [StarRing R] (i : ℕ) :
    IsStarProjection (characterPair τ (e τ i)) := by
  refine ⟨(isIdempotentElem_e i).map _, ?_⟩
  simp [IsSelfAdjoint, Prod.star_def]

variable {t : ℂ} {A F : Type*} [CStarAlgebra A] [FunLike F (BalancedProjectionAlgebra ℂ t) A]
  [AlgHomClass F ℂ (BalancedProjectionAlgebra ℂ t) A] (φ : F)

/-- **Universal property of the collapsed balanced projection algebra.** Outside the real
interval `[0, 1)`, each C⋆-representation by projections factors uniquely through the
character pair by a unital ⋆-homomorphism. -/
theorem existsUnique_starAlgHom_characterPair
    (hφ : ∀ i, IsSelfAdjoint (φ (e t i)))
    (ht : t ∉ ((↑) : ℝ → ℂ) '' Set.Ico 0 1) :
    ∃! ψ : ℂ × ℂ →⋆ₐ[ℂ] A, ∀ x, ψ (characterPair t x) = φ x := by
  have hp (i) : IsStarProjection (φ (e t i)) := ⟨(isIdempotentElem_e i).map φ, hφ i⟩
  have hf : ∀ x y, characterPair t x = characterPair t y → φ x = φ y := by
    intro x y h
    simp only [characterPair_apply, Prod.mk.injEq] at h
    rw [map_eq_character_smul_add_character_smul φ hp ht x,
      map_eq_character_smul_add_character_smul φ hp ht y, h.1, h.2]
  let f := (characterPair t).descend characterPair_surjective (AlgHom.ofClass φ) hf
  have hcomp (x) : f (characterPair t x) = φ x := AlgHom.descend_apply ..
  have happly (z : ℂ × ℂ) :
      f z = z.1 • φ (e t 0) + z.2 • (1 - φ (e t 0)) := by
    obtain ⟨x, rfl⟩ := characterPair_surjective (τ := t) z
    rw [hcomp, map_eq_character_smul_add_character_smul φ hp ht, characterPair_apply]
  have hstar (z : ℂ × ℂ) : f (star z) = star (f z) := by
    simp [happly, star_smul, (hφ 0).star_eq]
  refine ⟨{ f with map_star' := hstar }, hcomp, fun ψ hψ ↦ ?_⟩
  exact StarAlgHom.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := characterPair_surjective (τ := t) z
    exact (hψ x).trans (hcomp x).symm

/-- The universal C⋆-seminorm in the collapse regime is attained by the character pair. -/
theorem norm_map_le_norm_characterPair
    (hφ : ∀ i, IsSelfAdjoint (φ (e t i)))
    (ht : t ∉ ((↑) : ℝ → ℂ) '' Set.Ico 0 1) (x : BalancedProjectionAlgebra ℂ t) :
    ‖φ x‖ ≤ ‖characterPair t x‖ := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_starAlgHom_characterPair φ hφ ht
  rw [← hψ]
  exact NonUnitalStarAlgHom.norm_apply_le ψ _

end TauCeti.BalancedProjectionAlgebra
