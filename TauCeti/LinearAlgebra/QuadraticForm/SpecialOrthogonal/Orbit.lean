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
moved while a surrounding isotropic flag stays fixed.
-/

public section

open Module Submodule
open TauCeti.QuadraticMap

namespace QuadraticMap

noncomputable section

universe u v

variable {K : Type u} {V : Type v} [Field K] [NeZero (2 : K)]
  [AddCommGroup V] [Module K V]

/-- Inside a regular subspace `U` of dimension at least two, a special orthogonal transformation
carries any vector of `U` to any other of the same nonzero norm while fixing the orthogonal
complement of `U` pointwise. The ambient form need not be nondegenerate, and the ambient space need
not be finite-dimensional. -/
theorem exists_specialOrthogonal_map_eq_of_nondegenerate_restrict (Q : QuadraticForm K V)
    {U : Submodule K V} (hU : (Q.restrict U).Nondegenerate) (hrank : 2 ≤ finrank K U) {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : Q x = Q y) (hy0 : Q y ≠ 0) :
    ∃ g : specialOrthogonalGroup Q, (g : V ≃ₗ[K] V) x = y ∧
      ∀ v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U, (g : V ≃ₗ[K] V) v = v := by
  -- Both reflections used below are in vectors of `U`, so they fix `U`'s orthogonal complement.
  have hfix {u : V} (hu : u ∈ U) [Invertible (Q u)] {v : V}
      (hv : v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin U) : reflection Q u v = v :=
    reflection_apply_of_polar_eq_zero Q u (hv u hu)
  -- A pair of reflections has determinant one: by `reflectionPairSpecialOrthogonal` when `V` is
  -- finite-dimensional, and by Mathlib's convention that `det = 1` otherwise.
  have hpair (u w : V) [Invertible (Q u)] [Invertible (Q w)] : ∃ g : specialOrthogonalGroup Q,
      ∀ v, (g : V ≃ₗ[K] V) v = reflection Q u (reflection Q w v) := by
    by_cases hV : FiniteDimensional K V
    · exact ⟨reflectionPairSpecialOrthogonal Q u w,
        fun v ↦ reflectionPairSpecialOrthogonal_apply Q u w v⟩
    · refine ⟨⟨(reflectionOrthogonal Q u : V ≃ₗ[K] V) * reflectionOrthogonal Q w,
        mem_specialOrthogonalGroup_iff.mpr ⟨(orthogonalGroup Q).mul_mem
          (reflectionOrthogonal Q u).property (reflectionOrthogonal Q w).property,
          Units.ext <| (LinearEquiv.coe_det _).trans
            (LinearMap.det_eq_one_of_not_module_finite hV _)⟩⟩, fun v ↦ ?_⟩
      simp only [mul_apply_eq_comp, coe_reflectionOrthogonal]
  rcases isUnit_sub_or_add_of_map_eq Q x y hxy hy0 with hsub | hadd
  · let _ : Invertible (Q (x - y)) := hsub.invertible
    obtain ⟨z, hzy, hzQ⟩ :=
      exists_orthogonal_anisotropic (Q.restrict U) hU hrank (y := ⟨y, hy⟩) hy0
    let _ : Invertible (Q z) := (isUnit_iff_ne_zero.mpr hzQ).invertible
    obtain ⟨g, hg⟩ := hpair z (x - y)
    refine ⟨g, ?_, fun v hv ↦ ?_⟩
    · rw [hg, reflection_sub_apply_eq_of_map_eq Q x y hxy]
      exact reflection_apply_of_isOrtho Q z (by simpa [isOrtho_def] using hzy)
    · rw [hg, hfix (U.sub_mem hx hy) hv, hfix z.property hv]
  · let _ : Invertible (Q (x + y)) := hadd.invertible
    let _ : Invertible (Q y) := (isUnit_iff_ne_zero.mpr hy0).invertible
    obtain ⟨g, hg⟩ := hpair y (x + y)
    refine ⟨g, ?_, fun v hv ↦ ?_⟩
    · rw [hg, reflection_add_apply_eq_neg_of_map_eq Q x y hxy]
      simp
    · rw [hg, hfix (U.add_mem hx hy) hv, hfix hy hv]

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
