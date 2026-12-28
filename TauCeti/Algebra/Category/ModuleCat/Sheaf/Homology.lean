/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Topology.Sheaves.Abelian

/-!
# Exactness and acyclicity on module stalks

A short complex of sheaves of modules is exact if and only if it is exact at every
stalk. Applying this criterion at each degree detects acyclicity for any complex shape.

## References

The short complex criterion follows Mathlib's `TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`
for abelian sheaves, using `SheafOfModules.exact_stalkMapCommRing_of_exact` for module stalks.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.SheafOfModules

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})

/-- Exactness of a short complex of sheaves of modules is detected by its module stalks. -/
theorem exact_iff_forall_stalkFunctor_map_exact
    (S : ShortComplex (SheafOfModules.{u} (ringCatSheaf R))) :
    S.Exact ↔ ∀ y : X, (S.map (_root_.SheafOfModules.stalkFunctor R y)).Exact := by
  have hF (y : X) {M N : SheafOfModules.{u} (ringCatSheaf R)} (φ : M ⟶ N) :
      ⇑((_root_.SheafOfModules.stalkFunctor R y).map φ) =
        PresheafOfModules.stalkMapCommRing (S := R.obj) y φ.val :=
    funext (_root_.SheafOfModules.stalkFunctor_map_apply φ)
  constructor
  · intro h y
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
      ShortComplex.map_f, ShortComplex.map_g, hF, hF]
    exact _root_.SheafOfModules.exact_stalkMapCommRing_of_exact h y
  · intro h
    rw [← ShortComplex.exact_map_iff_of_faithful _ (_root_.SheafOfModules.toSheaf _),
      TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro y
    rw [ShortComplex.ab_exact_iff_function_exact]
    have hy := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h y)
    rw [ShortComplex.map_f, ShortComplex.map_g, hF, hF] at hy
    rw [PresheafOfModules.coe_stalkMapCommRing, PresheafOfModules.coe_stalkMapCommRing] at hy
    exact hy

/-- A complex of sheaves of modules is acyclic if and only if the complex of stalks
at every point is acyclic. -/
theorem acyclic_iff_forall_stalkFunctor
    {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (SheafOfModules.{u} (ringCatSheaf R)) c) :
    K.Acyclic ↔ ∀ y : X,
      (((_root_.SheafOfModules.stalkFunctor R y).mapHomologicalComplex c).obj K).Acyclic := by
  constructor
  · intro h y n
    exact (Functor.mapHomologicalComplex_obj_exactAt_iff _ _ _).2
      ((exact_iff_forall_stalkFunctor_map_exact R (K.sc n)).1 (h n) y)
  · intro h n
    exact (exact_iff_forall_stalkFunctor_map_exact R (K.sc n)).2 fun y ↦
      (Functor.mapHomologicalComplex_obj_exactAt_iff _ _ _).1 (h y n)

end CategoryTheory.Sheaf
