/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Homology.EulerCharacteristic.Semicharacteristic

/-!
# Semicharacteristics in the derived category

The semicharacteristic `CochainComplex.semicharacteristic C m` of a cochain complex of modules
only depends on the cohomology of `C` in degrees at most `m`. Since the homology functors on
cochain complexes factor through the derived category
(`DerivedCategory.homologyFunctorFactors`), complexes that become isomorphic in the derived
category, that is, complexes related by a zigzag of quasi-isomorphisms, have the same
semicharacteristic at every cutoff (`CochainComplex.semicharacteristic_eq_of_iso_Q`).
-/

public section

open CategoryTheory

universe w v u

namespace CochainComplex

variable {R : Type u} [Ring R] {C D : CochainComplex (ModuleCat.{v} R) ℤ}

/-- Complexes that become isomorphic in the derived category, that is, complexes related by a
zigzag of quasi-isomorphisms, have the same semicharacteristic at every cutoff. -/
theorem semicharacteristic_eq_of_iso_Q [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D) (m : ℤ) :
    C.semicharacteristic m = D.semicharacteristic m :=
  semicharacteristic_congr fun q _ ↦
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) q).symm.app C ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{v} R) q).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) q).app D).toLinearEquiv.finrank_eq

end CochainComplex
