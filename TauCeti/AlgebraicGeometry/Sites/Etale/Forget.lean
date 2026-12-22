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

For a scheme `X`, a functor `F : A ⥤ B` preserves sheafification on the small étale site of `X` as
soon as it does on the small affine étale site
(`AlgebraicGeometry.Scheme.preservesSheafification_smallEtaleTopology`). Mathlib proves
preservation of sheafification for small sites; the small étale site is not small, but the small
affine étale site is a dense subsite of it and essentially small, so the statement follows by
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

/-- A functor preserves sheafification on the small étale site as soon as it does on the small
affine étale site, which is a dense subsite. -/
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
