/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.ZModuleEquivalence
import TauCeti.CategoryTheory.CofilteredSystem
import TauCeti.CategoryTheory.Limits.Types.SectionOfCone

/-!
# Homology of an inverse limit of complexes of abelian groups

Let `s` be a limit cone over an inverse sequence `C` of complexes of abelian groups which is
Mittag-Leffler in each degree. This file compares the homology of the limit with the limit of
the homology groups, for limits given by any limit cone.

## Main results

* `CategoryTheory.Limits.IsLimit.surjective_sectionOfCone_homology`:
  The canonical map from the homology of `s.pt` to the compatible families of homology classes
  is surjective.
* `CategoryTheory.Limits.IsLimit.injective_sectionOfCone_homology`:
  The map is injective in degree `j` if the homology groups in each degree `i` with `c.Rel i j`
  are Mittag-Leffler.

## References

* A. Grothendieck, *Éléments de géométrie algébrique III₁*, Publ. Math. IHÉS 11 (1961), Chapter 0,
  Proposition 13.2.3.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti

open HomologicalComplex

namespace CategoryTheory.Limits.IsLimit

variable {ι : Type*} {c : ComplexShape ι}

/-- An abelian group as a `ℤ`-module, as a functor. -/
-- The term and homology comparisons reduce this to the inverse equivalence.
private noncomputable abbrev intMod : AddCommGrpCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv

variable {C : ℕᵒᵖ ⥤ HomologicalComplex AddCommGrpCat.{u} c} {s : Cone C} (hs : IsLimit s)
  (hC : ∀ i, (C ⋙ HomologicalComplex.eval _ c i ⋙ CategoryTheory.forget _).IsMittagLeffler)

include hC in
/-- The degreewise Mittag-Leffler condition makes the shift surjective over the integers. -/
private theorem shift_intMod_surjective (i : ι) : Function.Surjective
    (ComplexTower.term (C ⋙ intMod.{u}.mapHomologicalComplex c) i).shift := by
  apply ModuleTower.shift_surjective_of_isMittagLeffler
  exact (hC i).of_iso (Functor.isoWhiskerLeft (C ⋙ HomologicalComplex.eval _ c i)
    (Functor.isoWhiskerRight (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.counitIso
      (CategoryTheory.forget AddCommGrpCat)).symm)

include hs hC in
/-- For an inverse sequence of complexes of abelian groups with degreewise Mittag-Leffler
terms, the homology of the limit maps onto the limit of the homology groups. -/
theorem surjective_sectionOfCone_homology (j : ι) : Function.Surjective
    (Types.sectionOfCone
      ((homologyFunctor _ c j ⋙ CategoryTheory.forget AddCommGrpCat).mapCone s)) := by
  refine (Types.surjective_sectionOfCone_mapCone_iff (intModHomologyIso j) s).1 ?_
  intro y
  obtain ⟨x, hx⟩ := ComplexTower.coneHomologyToLim_surjective _
    (isLimitOfPreserves (intMod.{u}.mapHomologicalComplex c) hs)
    (shift_intMod_surjective hC) j
    ⟨fun n ↦ y.val (Opposite.op n), (ModuleTower.mem_lim _).2 fun n ↦ by
      rw [ComplexTower.homology_transition]
      exact y.property (homOfLE (Nat.le_succ n)).op⟩
  exact ⟨x, Subtype.ext (funext fun k ↦ (ComplexTower.coe_coneHomologyToLim_apply _
      ((intMod.{u}.mapHomologicalComplex c).mapCone s) j x _).symm.trans
    (congrFun (congrArg Subtype.val hx) k.unop))⟩

include hs hC in
/-- For an inverse sequence of complexes of abelian groups with degreewise Mittag-Leffler
terms, the homology of the limit in degree `j` maps injectively to the limit of the homology groups,
if the homology groups in each degree `i` with a differential to `j` are Mittag-Leffler. -/
theorem injective_sectionOfCone_homology (j : ι)
    (h : ∀ i, c.Rel i j → (C ⋙ homologyFunctor _ c i ⋙ CategoryTheory.forget _).IsMittagLeffler) :
    Function.Injective
      (Types.sectionOfCone
        ((homologyFunctor _ c j ⋙ CategoryTheory.forget AddCommGrpCat).mapCone s)) := by
  refine (Types.injective_sectionOfCone_mapCone_iff (intModHomologyIso j) s).1 ?_
  intro x y hxy
  refine (ComplexTower.coneHomologyToLim_bijective_of_subsingleton_limOne _
    (isLimitOfPreserves (intMod.{u}.mapHomologicalComplex c) hs)
    (shift_intMod_surjective hC) j fun i hi ↦ ?_).1 (Subtype.ext (funext fun n ↦ ?_))
  · exact ModuleTower.subsingleton_limOne_of_isMittagLeffler _
      ((h i hi).of_iso (Functor.isoWhiskerLeft C (intModHomologyIso i)).symm)
  · exact (ComplexTower.coe_coneHomologyToLim_apply _
        ((intMod.{u}.mapHomologicalComplex c).mapCone s) j x n).trans
      ((congrFun (congrArg Subtype.val hxy) (Opposite.op n)).trans
        (ComplexTower.coe_coneHomologyToLim_apply _
          ((intMod.{u}.mapHomologicalComplex c).mapCone s) j y n).symm)

end CategoryTheory.Limits.IsLimit
