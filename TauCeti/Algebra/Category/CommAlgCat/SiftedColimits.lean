/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.AlgCat.SiftedColimits
public import TauCeti.Algebra.Category.CommAlgCat.Colimits
public import TauCeti.CategoryTheory.Limits.Sifted

/-!
# Sifted colimits of commutative algebras are computed on underlying modules

If `J` is sifted and modules have colimits of shape `J`, for example if `J` is small, then the
forgetful functor from algebras to modules preserves these colimits too. So the underlying module
of a sifted colimit of commutative algebras is the colimit of the underlying modules. A nonempty
category with binary coproducts is sifted.

The algebras are treated in `TauCeti.Algebra.Category.AlgCat.SiftedColimits`, after the model of the
file `Mathlib.Algebra.Category.AlgCat.FilteredColimits` by Christian Merten. The step to commutative
algebras uses that the forgetful functor to algebras is fully faithful.

## Main results

* `TauCeti.CommAlgCat.forget₂AlgCatCreatesColimitsOfShape` specializes the creation criterion in
  `TauCeti.Algebra.Category.CommAlgCat.Colimits` to a category that is sifted or empty.
* For sifted `J` with `HasColimitsOfShape J (ModuleCat k)`, use `inferInstance` to prove
  that the forgetful functor to modules preserves these colimits.

## References

* J. Adámek, J. Rosický and E. M. Vitale, *Algebraic Theories*, Cambridge Tracts in Mathematics
  184 (2011), Chapter 2.
-/

public section

open CategoryTheory Limits

universe v u

noncomputable section

namespace TauCeti.CommAlgCat

variable {k : Type u} [CommRing k] {J : Type*} [Category* J]

/-- For a category `J` that is sifted or empty, the forgetful functor from commutative `k`-algebras
to `k`-algebras creates colimits of shape `J`. -/
instance forget₂AlgCatCreatesColimitsOfShape [IsSiftedOrEmpty J] :
    CreatesColimitsOfShape J (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)) :=
  forget₂AlgCatCreatesColimitsOfShapeOfCoconeObjs
    TauCeti.CategoryTheory.IsSiftedOrEmpty.cocone_objs

end TauCeti.CommAlgCat

end
