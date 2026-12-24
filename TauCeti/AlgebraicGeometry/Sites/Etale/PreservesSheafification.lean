/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Preservation of sheafification on the small étale site

Let `X` be a scheme and let `A` and `B` be categories such that restricting `A`-valued and
`B`-valued sheaves from the small étale site of `X` to the small affine étale site is essentially
surjective; this holds for sets and for modules over a ring, which have enough limits. A functor
`F : A ⥤ B` then preserves sheafification on the small étale site as soon as it does on the small
affine étale site (`AlgebraicGeometry.Scheme.preservesSheafification_smallEtaleTopology`). Mathlib
proves preservation of sheafification for small sites; the small étale site is not small, but the
small affine étale site is a dense subsite of it and essentially small, so the statement follows by
Mathlib's `CategoryTheory.GrothendieckTopology.PreservesSheafification.transport`.

In particular, for a ring `Λ`, the forgetful functor from `Λ`-modules to sets preserves
sheafification on the small étale site: the associated sheaf of a presheaf of `Λ`-modules has as
underlying sheaf of sets the sheaf associated to the underlying presheaf of sets.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- Let `A` and `B` be categories such that restricting sheaves with values in them from the small
étale site to the small affine étale site, a dense subsite, is essentially surjective; for instance
the categories of sets and of `Λ`-modules. A functor `F : A ⥤ B` preserves sheafification on the
small étale site as soon as it does on the small affine étale site. -/
instance preservesSheafification_smallEtaleTopology {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [((AffineEtale.Spec X).sheafPushforwardContinuous A (AffineEtale.topology X)
      (smallEtaleTopology X)).EssSurj]
    [((AffineEtale.Spec X).sheafPushforwardContinuous B (AffineEtale.topology X)
      (smallEtaleTopology X)).EssSurj]
    [(AffineEtale.topology X).PreservesSheafification F] :
    (smallEtaleTopology X).PreservesSheafification F :=
  GrothendieckTopology.PreservesSheafification.transport (smallEtaleTopology X)
    (AffineEtale.topology X) (AffineEtale.Spec X) B F

end AlgebraicGeometry.Scheme
