/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

/-!
# Faithful pivotal functors reflect sphericality

A pivotal functor preserves left and right traces. If it is faithful and its target is spherical,
then the left and right traces of every endomorphism in its source agree, so the source is
spherical. In particular, a rigid full monoidal subcategory of a spherical category is spherical for
every pivotal structure for which the inclusion is pivotal.

## Main results

* `CategoryTheory.Functor.sphericalCategory_of_faithful`: a faithful pivotal functor reflects
  sphericality.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]

/-- **A faithful pivotal functor reflects sphericality.** -/
theorem sphericalCategory_of_faithful [SphericalCategory D] (F : C ⥤ D) [F.Monoidal]
    [F.IsPivotal] [F.Faithful] : SphericalCategory C where
  leftTrace_eq_rightTrace f := by
    have h := SphericalCategory.leftTrace_eq_rightTrace (F.map f)
    rw [F.leftTrace_map, F.rightTrace_map, cancel_epi, cancel_mono] at h
    exact F.map_injective h

end CategoryTheory.Functor
