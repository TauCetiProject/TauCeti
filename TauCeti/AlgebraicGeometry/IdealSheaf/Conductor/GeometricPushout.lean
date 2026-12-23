/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Sections
public import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Recognition

/-!
# Reconstruction from the conductor square

For a finite schematically dominant morphism `f : X ⟶ Y`, its actual conductor
subschemes reconstruct `Y` as a geometric pushout: both the topology and the
structure sheaf are obtained by gluing `X` and the target conductor along the
source conductor. Consequently, compatible morphisms from these schemes to any
scheme descend uniquely to `Y`.

No reducedness, Noetherianity or birationality is required. In particular, this
applies to finite surjective morphisms with reduced target, using
`AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_isDominant`. The conductor
ideals retain their full scheme structures, including nilpotents.

The affine section comparison is
`AlgebraicGeometry.Scheme.Hom.isPullback_conductorSubschemeMap_appLE`;
the affine Ferrand theorem and gluing on the affine basis give the global result.

## References

* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131
  (2003), Introduction and Théorème 5.1.
* The Stacks Project, [Lemma 37.14.1](https://stacks.math.columbia.edu/tag/0ET0).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [IsSchemeTheoreticallyDominant f]

/-- The actual conductor square of a finite schematically dominant morphism is a
geometric pushout. In particular, its section rings form a pullback on every open
of the target, and its underlying spaces form a topological pushout. -/
theorem isGeometricPushout_conductorSubschemeMap :
    TauCeti.AlgebraicGeometry.IsGeometricPushout (f.conductor.comap f).subschemeι
      f.conductorSubschemeMap f f.conductor.subschemeι :=
  f.isPullback_conductorSubschemeMap.toCommSq.isGeometricPushout_of_isPullback_affineOpens
    f.isPullback_conductorSubschemeMap_appLE

/-- The actual conductor square of a finite schematically dominant morphism is a
pushout in the category of schemes. Its universal property holds for arbitrary
scheme targets. -/
theorem isPushout_conductorSubschemeMap :
    IsPushout (f.conductor.comap f).subschemeι f.conductorSubschemeMap f
      f.conductor.subschemeι :=
  f.isGeometricPushout_conductorSubschemeMap.isPushout

/-- If the conductor of a finite schematically dominant map is a given ideal sheaf,
any inverse image square of its closed subscheme is a geometric pushout. -/
theorem isGeometricPushout_of_isPullback_of_eq_conductor
    {W : Scheme.{u}}
    {I : Y.IdealSheafData} (hI : f.conductor = I)
    {i : W ⟶ X} {j : W ⟶ I.subscheme} (hc : IsPullback i j f I.subschemeι) :
    TauCeti.AlgebraicGeometry.IsGeometricPushout i j f I.subschemeι := by
  subst I
  exact f.isGeometricPushout_conductorSubschemeMap.of_isPullback
    f.isPullback_conductorSubschemeMap hc

end AlgebraicGeometry.Scheme.Hom
