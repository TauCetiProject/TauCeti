/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal

/-!
# Orbits of nondegenerate special orthogonal groups

A special orthogonal transformation carries any vector of a fixed nonzero norm to any other,
provided the nondegenerate quadratic space has dimension at least two. This is the linear-algebra
input for transitive actions on nonzero quadratic levels; see Lawson--Michelsohn, *Spin Geometry*,
Chapter I, Section 2.

The relative form `exists_specialOrthogonal_map_eq_of_nondegenerate_restrict` works inside a
regular subspace `U` of dimension at least two, possibly of a degenerate ambient space: the
transformation is a product of two reflections in vectors of `U`, so it moreover fixes the
orthogonal complement of `U` pointwise. This is how an anisotropic vector of a middle space is
moved while a surrounding isotropic flag stays fixed. Regularity of `U` is used only to find an
anisotropic vector of `U` orthogonal to the target; `exists_specialOrthogonal_map_eq_of_isOrtho`
takes such a vector as a hypothesis instead.
-/

public section

open Module Submodule
open TauCeti.QuadraticMap

namespace QuadraticMap

noncomputable section

universe u v

variable {K : Type u} {V : Type v} [Field K] [NeZero (2 : K)]
  [AddCommGroup V] [Module K V]

/-- A special orthogonal transformation carries a vector `x` of a subspace `U` to any vector `y` of
`U` with the same nonzero norm, provided `U` contains an anisotropic vector `z` orthogonal to `y`.
It is a product of two reflections in vectors of `U`, so it fixes the orthogonal complement of `U`
pointwise. Neither the ambient form nor `U` need be nondegenerate or finite-dimensional. -/
theorem exists_specialOrthogonal_map_eq_of_isOrtho (Q : QuadraticForm K V) {U : Submodule K V}
    {x y z : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hzy : Q.IsOrtho z y) (hz0 : Q z ≠ 0)
    (hxy : Q x = Q y) (hy0 : Q y ≠ 0) :
    ∃ g : specialOrthogonalGroup Q, (g : V ≃ₗ[K] V) x = y ∧
      ∀ v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U, (g : V ≃ₗ[K] V) v = v := by
  -- Both reflections used below are in vectors of `U`, so they fix `U`'s orthogonal complement.
  have hfix {u : V} (hu : u ∈ U) [Invertible (Q u)] {v : V}
      (hv : v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U) : reflection Q u v = v :=
    reflection_apply_of_polar_eq_zero Q u (hv u hu)
  rcases isUnit_sub_or_add_of_map_eq Q x y hxy hy0 with hsub | hadd
  · let _ : Invertible (Q (x - y)) := hsub.invertible
    let _ : Invertible (Q z) := (isUnit_iff_ne_zero.mpr hz0).invertible
    refine ⟨reflectionPairSpecialOrthogonal Q z (x - y), ?_, fun v hv ↦ ?_⟩
    · rw [reflectionPairSpecialOrthogonal_apply, reflection_sub_apply_eq_of_map_eq Q x y hxy]
      exact reflection_apply_of_isOrtho Q z hzy
    · rw [reflectionPairSpecialOrthogonal_apply, hfix (U.sub_mem hx hy) hv, hfix hz hv]
  · let _ : Invertible (Q (x + y)) := hadd.invertible
    let _ : Invertible (Q y) := (isUnit_iff_ne_zero.mpr hy0).invertible
    refine ⟨reflectionPairSpecialOrthogonal Q y (x + y), ?_, fun v hv ↦ ?_⟩
    · rw [reflectionPairSpecialOrthogonal_apply, reflection_add_apply_eq_neg_of_map_eq Q x y hxy]
      simp
    · rw [reflectionPairSpecialOrthogonal_apply, hfix (U.add_mem hx hy) hv, hfix hy hv]

/-- Inside a regular subspace `U` of dimension at least two, a special orthogonal transformation
carries any vector of `U` to any other of the same nonzero norm while fixing the orthogonal
complement of `U` pointwise. The ambient form need not be nondegenerate, and the ambient space need
not be finite-dimensional. -/
theorem exists_specialOrthogonal_map_eq_of_nondegenerate_restrict (Q : QuadraticForm K V)
    {U : Submodule K V} (hU : (Q.restrict U).Nondegenerate) (hrank : 2 ≤ finrank K U) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : Q x = Q y) (hy0 : Q y ≠ 0) :
    ∃ g : specialOrthogonalGroup Q, (g : V ≃ₗ[K] V) x = y ∧
      ∀ v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U, (g : V ≃ₗ[K] V) v = v := by
  obtain ⟨z, hzy, hzQ⟩ :=
    exists_orthogonal_anisotropic (Q.restrict U) hU hrank (y := ⟨y, hy⟩) hy0
  exact exists_specialOrthogonal_map_eq_of_isOrtho Q hx hy z.property
    (by simpa [isOrtho_def] using hzy) hzQ hxy hy0

/-- A nondegenerate special orthogonal group acts transitively on every nonzero quadratic level
set when the quadratic space has dimension at least two. -/
theorem exists_specialOrthogonal_map_eq_of_nondegenerate (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hrank : 2 ≤ finrank K V) {x y : V} (hxy : Q x = Q y)
    (hy : Q y ≠ 0) : ∃ g : specialOrthogonalGroup Q, (g : V ≃ₗ[K] V) x = y := by
  -- Apply the relative form to the whole space, viewed as the subspace `⊤`; `Q.restrict ⊤`
  -- evaluates `Q` at the underlying vector, so `Submodule.topEquiv` is an isometry.
  have hU : (Q.restrict ⊤).Nondegenerate :=
    (IsometryEquiv.nondegenerate_iff
      { Submodule.topEquiv with map_app' := fun _ ↦ rfl : (Q.restrict ⊤).IsometryEquiv Q }).mpr hQ
  obtain ⟨g, hg, -⟩ := exists_specialOrthogonal_map_eq_of_nondegenerate_restrict Q hU
    (by rwa [finrank_top]) mem_top mem_top hxy hy
  exact ⟨g, hg⟩

end

end QuadraticMap
