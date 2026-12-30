/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Sheaf
public import TauCeti.CategoryTheory.Action.Smooth.Site
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Sheaves of equivariant maps on smooth sets

For the jointly surjective site of smooth sets, maps into any action satisfy descent.
The theorem `Action.SmoothSet.isSheaf_restrictedYoneda_obj` supplies the set-valued sheaf condition
used to construct sheaves of modules from representations.
-/

public section

open CategoryTheory Limits

universe u

namespace Action.SmoothSet

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Equivariant maps to any `G`-set form a sheaf on smooth sets. -/
theorem isSheaf_restrictedYoneda_obj (X : Action (Type u) G) :
    Presheaf.IsSheaf (jointlySurjectivePretopology G).toGrothendieck
      ((Presheaf.restrictedYoneda (Action.isSmooth G).ι).obj X) :=
  -- SmoothSet.forgetToType forgets the action after the inclusion. Its map on
  -- points is therefore the action map used in both the cover and the lift.
  Functor.isSheaf_restrictedYoneda_obj (Action.isSmooth G).ι
    (fun h ↦ mem_toGrothendieck_jointlySurjectivePretopology_iff.1 h)
    (fun f k t v h ↦
      Types.exists_of_isPullback ((IsPullback.of_hasPullback f k).map (forgetToType G)) t v h) X

end Action.SmoothSet
