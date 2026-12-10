/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.ModularInvariant
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Map
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Topology.Homeomorph.Quotient

/-!
# The modular invariant is proper on a modular curve

Let `H ≤ SL(2, ℤ)` be a subgroup. Its orbits on `ℍ` are those of its effective image
`H.map sl2zToPSL2R` in `PSL(2, ℝ)` (`Subgroup.orbitRel_map_sl2zToPSL2R_iff`), so the two coarse
quotients are homeomorphic (`Subgroup.quotientHomeomorphQuotientMap`). The first is the quotient
on which `H`-invariant functions descend; the second is the open part `Y(H)` of the compactified
modular curve `X(H)`.

When `H` has finite index, the modular invariant `j` descends along the coarse quotient map
`Y(H) → Y(1)` to a proper map `Y(H) → ℂ` (`Subgroup.isProperMap_jQuotient_comp_map_of_le`): the
preimage of every compact set is compact. Indeed `X(H)` is compact, so the map
`X(H) → X(1) → ℙ¹(ℂ)`, given by the inclusion `H ≤ SL(2, ℤ)` followed by `jSphere`, is proper,
and it sends the cusps, and only these, to `∞`.

## Main definitions

* `Subgroup.quotientHomeomorphQuotientMap`: the homeomorphism `H \ ℍ ≃ₜ H.map sl2zToPSL2R \ ℍ`
  of coarse quotients.

## Main results

* `Subgroup.isProperMap_jQuotient_comp_map_of_le`: for `H` of finite index, the modular invariant
  is a proper map `Y(H) → ℂ`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, §§2.4 and 3.1.
-/
public noncomputable section

open MulAction Set Topology UpperHalfPlane
open TauCeti.ModularGroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- **`H` and its effective image have the same coarse quotient.** For `H ≤ SL(2, ℤ)`, the orbits
of `H` on `ℍ` are those of its image `H.map sl2zToPSL2R` in `PSL(2, ℝ)`
(`Subgroup.orbitRel_map_sl2zToPSL2R_iff`), so the identity of `ℍ` descends to a homeomorphism of
the coarse quotients. -/
def quotientHomeomorphQuotientMap :
    orbitRel.Quotient H ℍ ≃ₜ orbitRel.Quotient (H.map sl2zToPSL2R) ℍ :=
  Homeomorph.Quotient.congrRight fun z w ↦ by
    rw [orbitRel_map_sl2zToPSL2R_iff, orbitRel_apply, mem_orbit_iff, Subtype.exists]
    simp only [Subgroup.mk_smul, exists_prop]

/-- `Subgroup.quotientHomeomorphQuotientMap` sends the `H`-orbit of `z` to its orbit under the
effective image of `H`. -/
@[simp]
theorem quotientHomeomorphQuotientMap_mk (z : ℍ) :
    H.quotientHomeomorphQuotientMap (Quotient.mk _ z) = Quotient.mk _ z :=
  Homeomorph.Quotient.congrRight_mk _ z

variable [H.FiniteIndex]

/-- **The modular invariant is proper on `Y(H)`.** For a finite-index subgroup `H ≤ SL(2, ℤ)`,
the modular invariant on the coarse quotient `Y(H)` of the effective image of `H`, read through the
coarse quotient map `Y(H) → Y(1)`, is a proper map to `ℂ`: the preimage of every compact set is
compact. -/
theorem isProperMap_jQuotient_comp_map_of_le :
    IsProperMap fun p : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ ↦
      jQuotient (Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ)
        H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) p) := by
  set h := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  set g : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ → ℂ := fun p ↦
    jQuotient (Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) h) p)
  -- the map `X(H) → X(1) → ℙ¹(ℂ)` is proper, as `X(H)` is compact, and restricts to `g` on `Y(H)`
  have hF : IsProperMap (jSphere ∘ compactifiedQuotientMap h) :=
    (mdifferentiable_jSphere.continuous.comp (continuous_compactifiedQuotientMap h)).isProperMap
  have hFg : (jSphere ∘ compactifiedQuotientMap h) ∘ ofQuotient = (↑) ∘ g := by
    funext p
    simp only [Function.comp_apply, compactifiedQuotientMap_ofQuotient, jSphere_ofQuotient, g]
  refine isProperMap_iff_isCompact_preimage.2
    ⟨OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2
      (hFg ▸ hF.continuous.comp continuous_ofQuotient), fun K hK ↦ ?_⟩
  -- the cusps of `X(H)` are sent to `∞`
  have hsub : (jSphere ∘ compactifiedQuotientMap h) ⁻¹' ((↑) '' K) ⊆ range ofQuotient := by
    rintro (p | C) hx
    · exact ⟨p, rfl⟩
    · simp only [mem_preimage, Function.comp_apply, compactifiedQuotientMap_ofCusp,
        jSphere_ofCusp] at hx
      obtain ⟨_, -, hx⟩ := hx
      exact (OnePoint.coe_ne_infty _ hx).elim
  rw [← preimage_image_eq K OnePoint.coe_injective, ← preimage_comp, ← hFg, preimage_comp]
  exact isOpenEmbedding_ofQuotient.isInducing.isCompact_preimage'
    (hF.isCompact_preimage (hK.image OnePoint.continuous_coe)) hsub

end Subgroup
