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
-/

public section

universe u

open CategoryTheory Category MonoidalCategory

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
  -- `LightCondensed.discrete` is definitionally `constantSheaf`, and the tensor unit
  -- of `ModuleCat R` is definitionally `ModuleCat.of R R`.
  Projective.of_iso ((Sheaf.tensorUnitIsoConstantSheaf _ _).trans
    ((LightCondMod.LocallyConstant.functorIsoDiscrete R).app (ModuleCat.of R R)).symm)
    inferInstance

end LightCondensed
