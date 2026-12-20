/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Compact

import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation
import TauCeti.CategoryTheory.Triangulated.Compact.Basic

/-!
# Perfect complexes of modules are compact

Over a ring `A` in `Type u`, every perfect object of the derived category of `A`-modules, with
morphisms in `Type u`, is compact for coproducts. A finite projective module placed in any degree
is compact (`ModuleCat.isCompactForCoproducts_singleFunctor_obj`). A bounded complex of finite
projective modules is then reached by splitting off its top term in distinguished triangles of
the bounded homotopy category, and compact objects satisfy two out of three in distinguished
triangles.

## Main results

* `TauCeti.DerivedDeRham.IsPerfect.isCompactForCoproducts`: a perfect object is compact.

## References

* [Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT), the implication from
  perfect to compact.
-/

public section

open CategoryTheory Limits DerivedCategory ZeroObject TauCeti

universe u

namespace TauCeti.DerivedDeRham.IsPerfect

variable {A : Type u} [Ring A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- A perfect object of the derived category of `A`-modules is compact for coproducts. -/
theorem isCompactForCoproducts {K : DerivedCategory (ModuleCat.{u} A)} (hK : IsPerfect A K) :
    IsCompactForCoproducts K := by
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨e⟩⟩ := (isPerfect_iff K).1 hK
  have hP : CochainComplex.bounded _ P := (CochainComplex.bounded_iff _ _).2 ⟨a, b, ha, hb⟩
  let F : HomotopyCategory.Bounded (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
    HomotopyCategory.Bounded.ι _ ⋙ Qh
  let C := (compactAlong (𝟭 (DerivedCategory (ModuleCat.{u} A)))).inverseImage F
  have hC : C ((HomotopyCategory.Bounded.quotient _).obj ⟨P, hP⟩) := by
    refine HomotopyCategory.Bounded.prop_quotient_obj C ⟨P, hP⟩ fun i ↦ ?_
    have := hf i
    have := hp i
    simp only [C, ObjectProperty.prop_inverseImage_iff, compactAlong_id_iff]
    exact (ModuleCat.isCompactForCoproducts_singleFunctor_obj (P.X i) 0).of_iso
      ((singleFunctorIsoCompQh _ 0).app _ ≪≫ Qh.mapIso
        ((HomotopyCategory.Bounded.singleFunctorCompιIso _ 0).symm.app (P.X i)))
  simp only [C, ObjectProperty.prop_inverseImage_iff, compactAlong_id_iff] at hC
  exact hC.of_iso (Qh.mapIso (eqToIso (HomotopyCategory.Bounded.quotient_obj_obj _ ⟨P, hP⟩)) ≪≫
    (quotientCompQhIso _).app P ≪≫ e)

end TauCeti.DerivedDeRham.IsPerfect
