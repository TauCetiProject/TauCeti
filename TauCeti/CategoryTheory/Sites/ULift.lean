/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import TauCeti.Algebra.Category.ModuleCat.ULiftFilteredColimits

/-!
# Lifting the universe of abelian group or module coefficients preserves sheafification

On a small site `(C, J)`, the universe lift `AddCommGrpCat.uliftFunctor : AddCommGrpCat.{u} ⥤
AddCommGrpCat.{max u w}` preserves sheafification, for any target universe `w`
(`CategoryTheory.GrothendieckTopology.preservesSheafification_addCommGrpCat_uliftFunctor`): the
plus construction is built from filtered colimits over the opposite categories of covering sieves
and from multiequalizers, all `u`-small, and the universe lift preserves both. Through Mathlib's
`CategoryTheory.GrothendieckTopology.PreservesSheafification.transport`, this extends to sites
that are dense subsites of essentially small ones, such as the small étale site of a scheme.
The same holds for modules over a ring `R : Type u`, with the universe lift
`ModuleCat.uliftFunctor R`
(`CategoryTheory.GrothendieckTopology.preservesSheafification_moduleCat_uliftFunctor`), which
preserves filtered colimits (`ModuleCat.uliftFunctor_preservesFilteredColimitsOfSize`) and small
limits.
-/

public section

open CategoryTheory Limits

universe w u

namespace CategoryTheory.GrothendieckTopology

/-- On a small site, the universe lift of abelian groups preserves sheafification: it preserves
the `u`-small filtered colimits and multiequalizers of the plus construction. -/
instance preservesSheafification_addCommGrpCat_uliftFunctor {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) :
    J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, u} :=
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget AddCommGrpCat.{u}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u w}) :=
    preservesFilteredColimitsOfSize_shrink.{u, max u w, u, max u w} _
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget AddCommGrpCat.{max u w}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  instPreservesSheafification J AddCommGrpCat.uliftFunctor.{w, u}

/-- On a small site, the universe lift of modules over a ring `R : Type u` preserves
sheafification: it preserves the `u`-small filtered colimits and multiequalizers of the plus
construction. -/
instance preservesSheafification_moduleCat_uliftFunctor {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (R : Type u) [Ring R] :
    J.PreservesSheafification (ModuleCat.uliftFunctor.{w, u} R) :=
  have : PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{max u w} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, max u w, u, max u w} _
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget (ModuleCat.{max u w} R)) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget (ModuleCat.{u} R)) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ (ModuleCat.uliftFunctor.{w, u} R) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  instPreservesSheafification J (ModuleCat.uliftFunctor.{w, u} R)

end CategoryTheory.GrothendieckTopology
