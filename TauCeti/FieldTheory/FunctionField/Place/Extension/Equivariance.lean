/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-!
# Equivariance of place restriction across constant fields

Compatible automorphisms of an algebraic field extension transport places compatibly with
restriction, even when the two fields have different constant fields. This lets a group of
automorphisms act on places above an invariant set downstairs. Restriction maps each orbit of
extended automorphisms onto the corresponding orbit downstairs.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Section III.6.
-/

public section

namespace TauCeti.Place

variable {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
  [Algebra k K] [Algebra k F] [Algebra k E] [Algebra K E] [Algebra F E]
  [IsScalarTower k K E] [IsScalarTower k F E] [Algebra.IsIntegral F E]

/-- Restriction of places commutes with compatible automorphisms, allowing different
constant fields upstairs and downstairs. -/
theorem restrict_smul_of_algebraMap_eq (Q : Place K E) (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[K] E)
    (h : ∀ x, τ (algebraMap F E x) = algebraMap F E (σ x)) :
    (τ • Q).restrict k F = σ • Q.restrict k F := by
  have hinv (x : F) : τ.symm (algebraMap F E x) = algebraMap F E (σ.symm x) := by
    apply τ.injective
    simp [h]
  apply integers_injective
  ext x
  simp only [smul_eq_map, mem_integers_map_iff, AlgEquiv.symm_restrictScalars,
    AlgEquiv.restrictScalars_apply, mem_integers_restrict_iff, hinv]

/-- Restriction carries an orbit of extended automorphisms onto the orbit downstairs. -/
theorem image_restrict_orbit (Q : Place K E) (H : Subgroup (F ≃ₐ[k] F))
    (ρ : H →* (E ≃ₐ[K] E))
    (hρ : ∀ (σ : H) (x : F), ρ σ (algebraMap F E x) = algebraMap F E (σ.val x)) :
    (fun P : Place K E ↦ P.restrict k F) '' MulAction.orbit ρ.range Q =
      MulAction.orbit H (Q.restrict k F) := by
  ext P
  simp only [Set.mem_image, MulAction.mem_orbit_iff, Subgroup.smul_def]
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    obtain ⟨σ, hσ⟩ := τ.property
    exact ⟨σ, by rw [← hσ, restrict_smul_of_algebraMap_eq Q σ.val (ρ σ) (hρ σ)]⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨ρ σ • Q, ⟨⟨ρ σ, ⟨σ, rfl⟩⟩, rfl⟩,
      restrict_smul_of_algebraMap_eq Q σ.val (ρ σ) (hρ σ)⟩

end TauCeti.Place
