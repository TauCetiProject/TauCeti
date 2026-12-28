/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

/-!
# Half-exactness of `K₁`

Let `0 → J → A → Q → 0` be an extension of C⋆-algebras, possibly without unit: star
homomorphisms `ι : J → A` and `π : A → Q` with `ι` injective, `π` surjective and
`Function.Exact ι π`, that is `ker π = range ι`. This file proves that the induced sequence of
nonunital `K₁`-groups `K₁(J) → K₁(A) → K₁(Q)` is exact at `K₁(A)`
(`TauCeti.UnitizationKOne.range_map_eq_ker_map`).

Injectivity of `ι` and surjectivity of `π` cannot be dropped. Take `J = C(D)`, `A = C(𝕋)`,
`Q = 0`, with `ι` the restriction from the closed disc to its boundary circle and `π = 0`: then
`ι` is surjective, so `ker π = range ι`, but `K₁(C(D)) = 0` while `K₁(C(𝕋)) ≅ ℤ`. Dually, for
`J = 0`, `A = C(𝕋)`, `Q = C(D)` and `π` the composition with a continuous surjection `D → 𝕋`,
`π` is injective but kills the generator of `K₁(C(𝕋))`.

## Main results

* `TauCeti.UnitizationKOne.map_comp_map_eq_one`: the composite `K₁(J) → K₁(A) → K₁(Q)` is
  trivial.
* `TauCeti.UnitizationKOne.range_map_eq_ker_map`: `K₁(J) → K₁(A) → K₁(Q)` is exact at `K₁(A)`.
* `TauCeti.UnitizationKOne.map_injective_iff_of_exact`: `K₁(A) → K₁(Q)` is injective exactly when
  `K₁(J) → K₁(A)` is trivial.

## Implementation notes

The composite is trivial because `π ∘ ι = 0` and the zero star homomorphism induces the trivial
map. Conversely let `u` be an invertible matrix over `A⁺` whose class dies in `K₁(Q)`. After
stabilization its image `π⁺(u)` lies in the identity component of the general linear group over
`Q⁺`, and the identity component lifts along the surjection `π⁺`
(`RingHom.map_connectedComponentOfOne_GL_eq_of_surjective`): there is `w` in the identity
component over `A⁺` with `π⁺(w) = π⁺(u)`. Then `u w⁻¹` has the class of `u` and is congruent to
the identity modulo `J`, so it is the image of an invertible matrix over `J⁺`
(`TauCeti.exists_units_map_starMap_eq_of_units_map_starMap_eq_one`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), §8.2.
* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), §8.2.
-/

public section

namespace TauCeti

namespace UnitizationKOne

variable {J A Q : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q]

/-- The composite `K₁(J) → K₁(A) → K₁(Q)` of the maps induced by star homomorphisms with
`π ∘ ι = 0` is trivial. -/
theorem map_comp_map_eq_one {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} (h : π.comp ι = 0) :
    (map π).comp (map ι) = 1 := by
  rw [← map_comp, h, map_zero_eq_one]

/-- **Half-exactness of `K₁`.** For an extension `0 → J → A → Q → 0` of C⋆-algebras, given by an
injective star homomorphism `ι` and a surjective star homomorphism `π` with `ker π = range ι`, the
sequence `K₁(J) → K₁(A) → K₁(Q)` is exact at `K₁(A)`. -/
theorem range_map_eq_ker_map {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    (map ι).range = (map π).ker := by
  refine le_antisymm ((MonoidHom.range_le_ker_iff _ _).2 (map_comp_map_eq_one ?_)) fun x hx ↦ ?_
  · exact NonUnitalStarAlgHom.ext fun j ↦ by simpa using (h _).2 ⟨j, rfl⟩
  obtain ⟨n, u, hu⟩ := StableComponentGroup.exists_mk (x : StableComponentGroup (Unitization ℂ A))
  -- After stabilization the image of `u` over `Q⁺` lies in the identity component.
  have hx' : StableComponentGroup.mk _ n (Units.map (Unitization.starMap π :
      Unitization ℂ A →+* Unitization ℂ Q).mapMatrix.toMonoidHom u) = 1 := by
    have := congr_arg Subtype.val (MonoidHom.mem_ker.1 hx)
    rwa [coe_map, ← hu, StableComponentGroup.map_mk] at this
  obtain ⟨k, hk, hc⟩ := StableComponentGroup.mk_eq_one_iff.1 hx'
  rw [stabilizeGL_map] at hc
  -- Lift the identity component along `π⁺` and divide `u` by the lift.
  rw [← RingHom.map_connectedComponentOfOne_GL_eq_of_surjective
    (Unitization.starMap π : Unitization ℂ A →+* Unitization ℂ Q)
    (Unitization.continuous_starMap π) (Unitization.starMap_surjective hπ)] at hc
  obtain ⟨w, hw, hwu⟩ := hc
  obtain ⟨y, hy⟩ := exists_units_map_starMap_eq_of_units_map_starMap_eq_one hι
    (fun a ha ↦ (h a).1 ha) (g := stabilizeGL _ hk u * w⁻¹)
    (by rw [map_mul, map_inv]; exact mul_inv_eq_one.2 hwu.symm)
  refine ⟨⟨StableComponentGroup.mk _ k y, by rw [eq_top]; trivial⟩, Subtype.ext ?_⟩
  rw [coe_map, StableComponentGroup.map_mk, ← hu, hy, map_mul, map_inv,
    StableComponentGroup.mk_eq_one_of_mem_connectedComponentOfOne hw, inv_one, mul_one,
    StableComponentGroup.mk_stabilizeGL]

/-- For an extension `0 → J → A → Q → 0`, the homomorphism `K₁(A) → K₁(Q)` is injective exactly when
`K₁(J) → K₁(A)` is trivial. -/
theorem map_injective_iff_of_exact {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Function.Injective (map π) ↔ map ι = 1 := by
  rw [← MonoidHom.ker_eq_bot_iff, ← range_map_eq_ker_map hι hπ h, MonoidHom.range_eq_bot_iff]

end UnitizationKOne

end TauCeti
