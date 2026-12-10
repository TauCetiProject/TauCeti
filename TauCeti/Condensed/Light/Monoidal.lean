/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Condensed.Light.Monoidal

import Mathlib.Condensed.Light.Epi
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import TauCeti.CategoryTheory.Monoidal.FunctorCategory
import TauCeti.CategoryTheory.Sites.Linear

/-!
# Additivity and linearity of light condensed tensor products

The tensor product of light condensed modules is additive and linear in both variables.
Additivity follows from the closed symmetric monoidal structure. Linearity is transported from
presheaves through linear sheafification.

The tensor unit, the free module on a point, is projective: every surjection of light profinite
sets onto a point has a section.
-/

public section

universe u

open CategoryTheory Category MonoidalCategory

namespace LightCondensed

variable {R : Type u} [CommRing R]

/-- The tensor product of light condensed modules is additive in both variables. -/
instance monoidalPreadditive : MonoidalPreadditive (LightCondMod R) := by
  have : Limits.HasBinaryCoproducts (LightCondMod R) :=
    Limits.hasBinaryCoproducts_of_hasBinaryBiproducts
  exact TauCeti.monoidalPreadditive_of_isLeftAdjoint _

/-- The tensor product of light condensed modules is linear in both variables. -/
instance monoidalLinear : MonoidalLinear R (LightCondMod R) := by
  have (A : LightCondMod R) : (tensorLeft A).Linear R := by
    let J := coherentTopology LightProfinite.{u}
    let I := sheafToPresheaf J (ModuleCat.{u} R)
    let Q := presheafToSheaf J (ModuleCat.{u} R)
    let adj : Q ⊣ I := sheafificationAdjunction J (ModuleCat.{u} R)
    have e : (I ⋙ tensorLeft (I.obj A)) ⋙ Q ≅ tensorLeft A :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft I (Functor.Monoidal.commTensorLeft Q (I.obj A)).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (asIso adj.counit) _ ≪≫
        Functor.leftUnitor _ ≪≫
        (tensoringLeft _).mapIso (asIso (adj.counit.app A))
    exact Functor.linear_of_iso _ e
  exact
    { whiskerLeft_smul A {_ _} r f := (tensorLeft A).map_smul r f
      smul_whiskerRight r {_ _} f A := by
        have := Functor.linear_of_iso R (BraidedCategory.tensorLeftIsoTensorRight A)
        exact (tensorRight A).map_smul r f }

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
  rw [Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp,
    CartesianMonoidalCategory.toUnit_unique (s ≫ π) (𝟙 _), CategoryTheory.Functor.map_id,
    Category.id_comp]

end LightCondensed
