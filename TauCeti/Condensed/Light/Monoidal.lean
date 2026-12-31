/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Condensed.Discrete.Module
public import Mathlib.Condensed.Light.Monoidal
public import TauCeti.CategoryTheory.Sites.Monoidal.Exact

import Mathlib.Condensed.Light.Epi

/-!
# The tensor unit of light condensed modules

The tensor product of light condensed modules is additive and linear in both variables, by the
instances `CategoryTheory.Sheaf.monoidalPreadditive` and `CategoryTheory.Sheaf.monoidalLinear` for
sheaves on any site.

The tensor unit, the free module on a point, is projective: every surjection of light profinite
sets onto a point has a section. So is the discrete module `R`, which is the tensor unit.

Consequently, for a family of modules `Mᵢ`, every map from the discrete module `R` to the cokernel
of the comparison map from the discrete module on `∏ᵢ Mᵢ` to the product of the discrete modules
`Mᵢ` is zero (`TauCeti.hom_cokernel_piComparison_locallyConstant_eq_zero`): it lifts to the
product, and the lift factors through the comparison map since the discrete module functor is
fully faithful.
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory

namespace LightCondensed

variable {R : Type u} [CommRing R]

/-- The tensor unit of light condensed modules is projective. -/
instance projective_tensorUnit : Projective (𝟙_ (LightCondMod R)) := by
  refine Projective.of_iso (Functor.Monoidal.εIso (lightProfiniteToLightCondSet ⋙ free R)).symm
    ⟨fun {_ _} p e _ ↦ ?_⟩
  -- Lift `p` along a light profinite cover `π` of the point, then restrict to a point of it.
  obtain ⟨T, π, g, hπ, h⟩ := LightCondMod.factorsThru_lightProfinite_epi_of_epi R e p
  obtain ⟨t, -⟩ := (LightProfinite.epi_iff_surjective π).mp hπ
    (CartesianMonoidalCategory.toUnit (LightProfinite.of PUnit.{u + 1}) PUnit.unit)
  let s : 𝟙_ LightProfinite.{u} ⟶ T := CompHausLike.ofHom _ (ContinuousMap.const _ t)
  refine ⟨(lightProfiniteToLightCondSet ⋙ free R).map s ≫ g, ?_⟩
  rw [Category.assoc, ← h, ← Functor.map_comp_assoc,
    CartesianMonoidalCategory.toUnit_unique (s ≫ π) (𝟙 _)]
  simp

/-- The discrete module `R` is a projective light condensed module, as it is the tensor unit. -/
instance projective_locallyConstant_self :
    Projective ((LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) :=
  Projective.of_iso ((Sheaf.tensorUnitIsoConstantSheaf _ _).trans
    ((LightCondMod.LocallyConstant.functorIsoDiscrete R).app (ModuleCat.of R R)).symm)
    inferInstance

end LightCondensed

namespace TauCeti

variable (R : Type u) [CommRing R]

/-- Every map from the discrete module `R` to the cokernel of the comparison map from the
discrete module on a product `∏ᵢ Mᵢ` to the product of the discrete modules `Mᵢ` is zero. -/
theorem hom_cokernel_piComparison_locallyConstant_eq_zero {ι : Type*} (M : ι → ModuleCat.{u} R)
    [HasProduct M] [HasProduct fun i ↦ (LightCondMod.LocallyConstant.functor R).obj (M i)]
    (g : (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) ⟶
      cokernel (piComparison (LightCondMod.LocallyConstant.functor R) M)) :
    g = 0 := by
  -- Lift `g` to the product, as the discrete module `R` is projective. Since the discrete module
  -- functor is fully faithful, the lift factors through the comparison map.
  obtain ⟨g', rfl⟩ : ∃ g', g' ≫ cokernel.π _ = g := ⟨_, Projective.factorThru_comp _ _⟩
  have hg' : (LightCondMod.LocallyConstant.functor R).map
      (Pi.lift fun n ↦ (LightCondMod.LocallyConstant.functor R).preimage (g' ≫ Pi.π _ n)) ≫
        piComparison _ _ = g' := by
    rw [map_lift_piComparison]
    exact Pi.hom_ext _ _ fun n ↦ by rw [Pi.lift_comp_π, Functor.map_preimage]
  rw [← hg', Category.assoc, cokernel.condition, comp_zero]

end TauCeti
