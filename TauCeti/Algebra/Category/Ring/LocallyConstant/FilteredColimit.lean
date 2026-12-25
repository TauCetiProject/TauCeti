/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Locally constant functions on spectra and filtered colimits of rings

The functor `CommRingCat.locallyConstantSpec Λ`, sending a ring `A` to the group of locally
constant functions `Spec A → Λ`, turns filtered colimits of rings into colimits of groups. Its
underlying functor to types is `PrimeSpectrum.locallyConstantFunctor Λ`
(`CommRingCat.locallyConstantSpec_comp_forget`), which commutes with filtered colimits
(`PrimeSpectrum.isColimitMapCoconeLocallyConstantFunctor`); the forgetful functor of abelian
groups preserves filtered colimits and reflects isomorphisms, so it reflects these colimits.

## Main results

* `CommRingCat.isColimitMapCoconeLocallyConstantSpec`: `locallyConstantSpec Λ` sends filtered
  colimit cocones of rings to colimit cocones.
* `CommRingCat.preservesFilteredColimitsOfSize_locallyConstantSpec`: `locallyConstantSpec Λ`
  preserves filtered colimits.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), via https://github.com/leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6`: file `src/Lib/Cohomology/Etale/FilteredLimits.lean`
(`isFilteredColimit_locConstSpec`). Here the result is stated as `IsColimit` for
`CommRingCat.locallyConstantSpec`, reflected from the underlying types.
-/

public section

open CategoryTheory Limits

universe w u

namespace CommRingCat

variable {Λ : Type w} [AddCommGroup Λ]

/-- Locally constant functions `Spec A → Λ` commute with filtered colimits of rings. -/
noncomputable def isColimitMapCoconeLocallyConstantSpec {J : Type u} [SmallCategory J]
    [IsFiltered J] {L : J ⥤ CommRingCat.{u}} {c : Cocone L} (hc : IsColimit c) :
    IsColimit ((locallyConstantSpec Λ).mapCocone c) :=
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u w}) :=
    preservesFilteredColimitsOfSize_shrink.{u, w, u, w} _
  have : ReflectsColimit (L ⋙ locallyConstantSpec Λ) (forget AddCommGrpCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  -- `locallyConstantSpec Λ ⋙ forget AddCommGrpCat` is `PrimeSpectrum.locallyConstantFunctor Λ`
  -- by definition (`locallyConstantSpec_comp_forget`)
  isColimitOfReflects (forget AddCommGrpCat)
    (PrimeSpectrum.isColimitMapCoconeLocallyConstantFunctor.{u, w} hc)

/-- `locallyConstantSpec Λ` preserves filtered colimits of rings. -/
instance preservesFilteredColimitsOfSize_locallyConstantSpec :
    PreservesFilteredColimitsOfSize.{u, u} (locallyConstantSpec.{w, u} Λ) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := ⟨fun hc ↦ ⟨isColimitMapCoconeLocallyConstantSpec hc⟩⟩ }

end CommRingCat
