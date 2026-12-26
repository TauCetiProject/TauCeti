/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Characterization
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Condensed.Epi
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Discrete objects in the derived category of condensed modules

Let `R` be a ring. Evaluation at a point is an exact functor from condensed `R`-modules to
`R`-modules, because a point is extremally disconnected. It is right adjoint to the exact functor
which sends an `R`-module to the associated discrete condensed module. So the unbounded derived
category of `R` embeds into that of condensed `R`-modules, as the full subcategory of objects with
discrete cohomology.

## Main statements

* `CondensedMod.derivedDiscreteUnderlyingAdj`: the functor `D(R) ⥤ D(CondensedMod R)` induced by
  `Condensed.discrete` is left adjoint to the functor induced by evaluation at a point.
* `CondensedMod.fullyFaithfulDerivedDiscrete`: the functor `D(R) ⥤ D(CondensedMod R)` is fully
  faithful.
* `CondensedMod.mem_essImage_derivedDiscrete_iff`: an object of `D(CondensedMod R)` comes from
  `D(R)` if and only if each of its cohomology modules is discrete.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459][fargues-scholze2021], Proposition VII.6.4, for condensed rings `A`. The case
  here is the condensed ring of locally constant functions with values in `R`.
-/

public section

noncomputable section

open CategoryTheory Limits Condensed DerivedCategory Opposite

universe w₁ w₂ u

namespace CondensedMod

variable (R : Type (u + 1)) [Ring R]

/-- Evaluation at a point is additive on condensed modules. -/
instance additive_underlying : (underlying (ModuleCat.{u + 1} R)).Additive where
  map_add := rfl

/-- A point is extremally disconnected, so evaluation at it preserves epimorphisms of condensed
modules. -/
instance preservesEpimorphisms_underlying :
    (underlying (ModuleCat.{u + 1} R)).PreservesEpimorphisms where
  preserves f hf := (ModuleCat.epi_iff_surjective _).mpr
    ((epi_iff_surjective_on_stonean R f).mp hf (Stonean.of PUnit.{u + 1}))

/-- Evaluation at a point is left exact on condensed modules. -/
instance preservesFiniteLimits_underlying :
    PreservesFiniteLimits (underlying (ModuleCat.{u + 1} R)) :=
  have := (discreteUnderlyingAdj (ModuleCat.{u + 1} R)).rightAdjoint_preservesLimits
  inferInstance

/-- Evaluation at a point is right exact on condensed modules. -/
instance preservesFiniteColimits_underlying :
    PreservesFiniteColimits (underlying (ModuleCat.{u + 1} R)) :=
  have := (underlying (ModuleCat.{u + 1} R)).preservesHomology_of_preservesEpis_and_kernels
  (underlying (ModuleCat.{u + 1} R)).preservesFiniteColimits_of_preservesHomology

/-- The functor to discrete condensed modules is additive. -/
instance additive_discrete : (discrete (ModuleCat.{u + 1} R)).Additive :=
  (discreteUnderlyingAdj (ModuleCat.{u + 1} R)).left_adjoint_additive

/-- The functor to discrete condensed modules is left exact. -/
instance preservesFiniteLimits_discrete :
    PreservesFiniteLimits (discrete (ModuleCat.{u + 1} R)) :=
  inferInstanceAs (PreservesFiniteLimits (constantSheaf _ _))

/-- The functor to discrete condensed modules is right exact. -/
instance preservesFiniteColimits_discrete :
    PreservesFiniteColimits (discrete (ModuleCat.{u + 1} R)) :=
  have := (discreteUnderlyingAdj (ModuleCat.{u + 1} R)).leftAdjoint_preservesColimits
  inferInstance

variable [HasDerivedCategory.{w₁} (ModuleCat.{u + 1} R)]
  [HasDerivedCategory.{w₂} (CondensedMod.{u} R)]

/-- The functor `D(R) ⥤ D(CondensedMod R)` induced by the discrete condensed modules is left adjoint
to the functor induced by evaluation at a point. -/
def derivedDiscreteUnderlyingAdj :
    (discrete (ModuleCat.{u + 1} R)).mapDerivedCategory ⊣
      (underlying (ModuleCat.{u + 1} R)).mapDerivedCategory :=
  (discreteUnderlyingAdj (ModuleCat.{u + 1} R)).mapDerivedCategory

/-- The derived adjunction is induced by `Condensed.discreteUnderlyingAdj`. Its unit and counit are
computed by `CategoryTheory.Adjunction.mapDerivedCategory_unit` and
`CategoryTheory.Adjunction.mapDerivedCategory_counit`. -/
theorem derivedDiscreteUnderlyingAdj_def :
    derivedDiscreteUnderlyingAdj.{w₁, w₂} R =
      (discreteUnderlyingAdj (ModuleCat.{u + 1} R)).mapDerivedCategory :=
  (rfl)

/-- The derived category of `R` embeds into the derived category of condensed `R`-modules, by the
functor that sends a module to its discrete condensed module. -/
def fullyFaithfulDerivedDiscrete :
    (discrete (ModuleCat.{u + 1} R)).mapDerivedCategory.FullyFaithful :=
  (discreteUnderlyingAdj (ModuleCat.{u + 1} R)).fullyFaithfulMapDerivedCategoryLeft

variable {R}

/-- An object of the derived category of condensed `R`-modules comes from the derived category of
`R` if and only if each of its cohomology modules is discrete. -/
theorem mem_essImage_derivedDiscrete_iff (K : DerivedCategory (CondensedMod.{u} R)) :
    (discrete (ModuleCat.{u + 1} R)).mapDerivedCategory.essImage K ↔
      ∀ n : ℤ, ((homologyFunctor (CondensedMod.{u} R) n).obj K).IsDiscrete := by
  have := (fullyFaithfulDerivedDiscrete R).full
  have := (fullyFaithfulDerivedDiscrete R).faithful
  rw [← (derivedDiscreteUnderlyingAdj R).isIso_counit_app_iff_mem_essImage,
    derivedDiscreteUnderlyingAdj_def, Adjunction.isIso_mapDerivedCategory_counit_app_iff]
  exact forall_congr' fun n ↦ (Sheaf.isConstant_iff_isIso_counit_app' _ CompHaus.isTerminalPUnit
    (discreteUnderlyingAdj (ModuleCat.{u + 1} R)) _).symm

end CondensedMod
