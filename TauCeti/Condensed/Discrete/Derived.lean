/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Discrete.Characterization
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.Condensed.Discrete.Exact

/-!
# Discrete objects in the derived category of condensed modules

Let `R` be a ring. Evaluation at a point is an exact functor from condensed `R`-modules to
`R`-modules, because a point is extremally disconnected. It is right adjoint to the exact functor
which sends an `R`-module to the associated discrete condensed module. So the unbounded derived
category of `R` embeds into that of condensed `R`-modules, as the full subcategory of objects with
discrete cohomology.

## Main statements

* `CondensedMod.fullyFaithfulMapDerivedCategoryDiscrete`:
  the functor `D(R) ⥤ D(CondensedMod R)` is fully
  faithful.
* `DerivedCategory.mem_essImage_mapDerivedCategory_discrete_iff`:
  an object of `D(CondensedMod R)` comes from
  `D(R)` if and only if each of its cohomology modules is discrete.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VII.6.4](https://arxiv.org/abs/2102.13459). We treat condensed `R`-modules.
  These correspond to modules over the condensed ring of locally constant functions with
  values in `R`. This identification is not formalised here.
-/

public section

noncomputable section

open CategoryTheory Condensed DerivedCategory

universe w₁ w₂ u

namespace CondensedMod

variable (R : Type (u + 1)) [Ring R]

variable [HasDerivedCategory.{w₁} (ModuleCat.{u + 1} R)]
  [HasDerivedCategory.{w₂} (CondensedMod.{u} R)]

/-- The derived category of `R` embeds into the derived category of condensed `R`-modules, by the
functor that sends a module to its discrete condensed module. -/
def fullyFaithfulMapDerivedCategoryDiscrete :
    (discrete (ModuleCat.{u + 1} R)).mapDerivedCategory.FullyFaithful :=
  (discreteUnderlyingAdj (ModuleCat.{u + 1} R)).fullyFaithfulMapDerivedCategoryLeft

/-- The derived discrete functor is full. -/
instance full_mapDerivedCategory_discrete :
    (discrete (ModuleCat.{u + 1} R)).mapDerivedCategory.Full :=
  (fullyFaithfulMapDerivedCategoryDiscrete R).full

/-- The derived discrete functor is faithful. -/
instance faithful_mapDerivedCategory_discrete :
    (discrete (ModuleCat.{u + 1} R)).mapDerivedCategory.Faithful :=
  (fullyFaithfulMapDerivedCategoryDiscrete R).faithful

variable {R}

/-- An object of the derived category of condensed `R`-modules comes from the derived category of
`R` if and only if each of its cohomology modules is discrete. -/
theorem _root_.DerivedCategory.mem_essImage_mapDerivedCategory_discrete_iff
    (K : DerivedCategory (CondensedMod.{u} R)) :
    (discrete (ModuleCat.{u + 1} R)).mapDerivedCategory.essImage K ↔
      ∀ n : ℤ, ((homologyFunctor (CondensedMod.{u} R) n).obj K).IsDiscrete := by
  let adj := discreteUnderlyingAdj (ModuleCat.{u + 1} R)
  rw [adj.mem_essImage_mapDerivedCategory_left_iff]
  exact forall_congr' fun _ ↦
    (Sheaf.isConstant_iff_mem_essImage _ CompHaus.isTerminalPUnit adj _).symm

end CondensedMod
