/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local constancy of inflated characters

A multiplicative character `χ` of a topological monoid `R` whose inverse on the units of `R` is
inflated from a character `η` along a local homomorphism `π` is locally constant as soon as `π`
is (`MulChar.isLocallyConstant_of_comp_eq_inv`). This applies to tame characters of the integers
`O` of a non-archimedean local field: `χ⁻¹` on `O^×` is inflated from a character of the residue
ring along the reduction `O → O / ϖ O`, which is constant on the open cosets of `ϖ O`
(`TauCeti.isLocallyConstant_of_ker_eq_span`).

Conversely, a locally constant character with values in a nontrivial monoid with zero makes the
units of `R`, where it is nonzero, a closed and open set (`MulChar.isClopen_setOf_isUnit`).

## References

The hypothesis is the tame condition of `New.TameLocalChar`, in
grh-lean @72fead1, `grh/src/Lib/Adelic/Adeles/LocalFactors.lean` (Apache 2.0).
-/

public section

namespace MulChar

/-- A character whose inverse on units is inflated along a locally constant local homomorphism
is locally constant. This applies to tame characters, whose inverse on units is inflated from a
character of a residue ring. -/
theorem isLocallyConstant_of_comp_eq_inv {R S F C : Type*} [CommMonoid R] [TopologicalSpace R]
    [CommMonoid S] [FunLike F R S] [CommMonoidWithZero C]
    (χ : MulChar R C) {π : F} [IsLocalHom π] (hπ : IsLocallyConstant π) (η : MulChar S C)
    (hχ : ∀ x, IsUnit x → η (π x) = χ⁻¹ x) : IsLocallyConstant χ := by
  have h : ⇑χ⁻¹ = fun x ↦ η (π x) := by
    funext x
    by_cases hx : IsUnit x
    · rw [hχ x hx]
    · rw [χ⁻¹.map_nonunit hx, η.map_nonunit (mt (isUnit_of_map_unit π x) hx)]
  have hfun : ⇑χ = fun x ↦ Ring.inverse (η (π x)) := by
    funext x
    rw [← inv_inv χ, inv_apply_eq_inv, h]
  rw [hfun]
  exact (hπ.comp η).comp Ring.inverse

/-- If a multiplicative character with values in a nontrivial monoid with zero is locally
constant, then the units, where it is nonzero, form a closed and open set. -/
theorem isClopen_setOf_isUnit {R C : Type*} [CommMonoid R] [TopologicalSpace R]
    [CommMonoidWithZero C] [Nontrivial C] {χ : MulChar R C} (hχ : IsLocallyConstant χ) :
    IsClopen {u : R | IsUnit u} := by
  convert (hχ.isClopen_fiber 0).compl using 1
  ext u
  by_cases hu : IsUnit u
  · simp [hu, (hu.map χ).ne_zero]
  · simp [hu]

end MulChar
