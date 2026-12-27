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
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.CofilteredSystem
import TauCeti.CategoryTheory.Limits.Types.SectionOfCone

/-!
# Homology of an inverse limit of complexes of abelian groups

Let `s` be a limit cone over an inverse sequence `C` of complexes of abelian groups whose transition
maps are surjective in each degree. This file compares the homology of the limit with the limit of
the homology groups, for limits given by any limit cone.

## Main results

* `HomologicalComplex.surjective_sectionOfCone_homology`: under these hypotheses, the canonical map
  from the homology of `s.pt` to the compatible families of homology classes is surjective.
* `HomologicalComplex.injective_sectionOfCone_homology`: under these hypotheses, it is injective in
  degree `j`, if the homology groups in each degree `i` with `c.Rel i j` are Mittag-Leffler.

## References

* A. Grothendieck, *Éléments de géométrie algébrique III₁*, Publ. Math. IHÉS 11 (1961), Chapter 0,
  Proposition 13.2.3.
-/

public section

universe u

open CategoryTheory Limits Opposite TauCeti

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι}

/-- An abelian group as a `ℤ`-module, as a functor. -/
private noncomputable abbrev intMod : AddCommGrpCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv

/-- The homology of a complex of abelian groups does not change when it is read over `ℤ`. -/
private noncomputable def intModHomologyIso (j : ι) :
    intMod.{u}.mapHomologicalComplex c ⋙ homologyFunctor (ModuleCat.{u} ℤ) c j ⋙
      CategoryTheory.forget _ ≅
      homologyFunctor AddCommGrpCat.{u} c j ⋙ CategoryTheory.forget _ :=
  Functor.isoWhiskerRight (intMod.{u}.mapHomologicalComplexCompHomologyFunctorIso c j)
      (CategoryTheory.forget _) ≪≫
    Functor.isoWhiskerLeft (homologyFunctor AddCommGrpCat.{u} c j)
      (Functor.isoWhiskerRight (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence.counitIso
        (CategoryTheory.forget AddCommGrpCat))

variable {C : ℕᵒᵖ ⥤ HomologicalComplex AddCommGrpCat.{u} c} {s : Cone C} (hs : IsLimit s)
  (hC : ∀ n i, Function.Surjective ((C.map (homOfLE (Nat.le_succ n)).op).f i))

/-- A limit cone of complexes of abelian groups is a limit cone over `ℤ`. -/
private noncomputable def isLimitIntModMapCone :
    IsLimit ((intMod.{u}.mapHomologicalComplex c).mapCone s) :=
  isLimitOfEval _ _ fun i ↦ isLimitOfPreserves (eval _ c i ⋙ intMod) hs

include hC in
/-- Degreewise surjective transition maps make the shift of the tower surjective. -/
private theorem shift_intMod_surjective (i : ι) : Function.Surjective
    (ComplexTower.term (C ⋙ intMod.{u}.mapHomologicalComplex c) i).shift := by
  refine ModuleTower.shift_surjective _ fun n ↦ ?_
  have := (AddCommGrpCat.epi_iff_surjective _).2 (hC n i)
  rw [ModuleTower.transition_def]
  exact (ModuleCat.epi_iff_surjective
    (intMod.map ((C.map (homOfLE (Nat.le_succ n)).op).f i))).1 inferInstance

include hs hC in
/-- For an inverse sequence of complexes of abelian groups with degreewise surjective transition
maps, the homology of the limit maps onto the limit of the homology groups. -/
theorem surjective_sectionOfCone_homology (j : ι) : Function.Surjective
    (Types.sectionOfCone
      ((homologyFunctor _ c j ⋙ CategoryTheory.forget AddCommGrpCat).mapCone s)) := by
  refine (Types.surjective_sectionOfCone_mapCone_iff (intModHomologyIso j) s).1 ?_
  intro y
  obtain ⟨x, hx⟩ := ComplexTower.coneHomologyToLim_surjective (isLimitIntModMapCone hs)
    (shift_intMod_surjective hC) j
    ⟨fun n ↦ y.val (op n), (ModuleTower.mem_lim _).2 fun n ↦ by
      rw [ComplexTower.homology_transition]
      exact y.property (homOfLE (Nat.le_succ n)).op⟩
  exact ⟨x, Subtype.ext (funext fun k ↦ (ComplexTower.coe_coneHomologyToLim_apply
      ((intMod.{u}.mapHomologicalComplex c).mapCone s) j x _).symm.trans
    (congrFun (congrArg Subtype.val hx) k.unop))⟩

include hs hC in
/-- For an inverse sequence of complexes of abelian groups with degreewise surjective transition
maps, the homology of the limit in degree `j` maps injectively to the limit of the homology groups,
if the homology groups in each degree `i` with a differential to `j` are Mittag-Leffler. -/
theorem injective_sectionOfCone_homology (j : ι)
    (h : ∀ i, c.Rel i j → (C ⋙ homologyFunctor _ c i ⋙ CategoryTheory.forget _).IsMittagLeffler) :
    Function.Injective
      (Types.sectionOfCone
        ((homologyFunctor _ c j ⋙ CategoryTheory.forget AddCommGrpCat).mapCone s)) := by
  refine (Types.injective_sectionOfCone_mapCone_iff (intModHomologyIso j) s).1 ?_
  intro x y hxy
  refine (ComplexTower.coneHomologyToLim_bijective_of_subsingleton_limOne (isLimitIntModMapCone hs)
    (shift_intMod_surjective hC) j fun i hi ↦ ?_).1 (Subtype.ext (funext fun n ↦ ?_))
  · exact ModuleTower.subsingleton_limOne_of_isMittagLeffler _
      ((h i hi).of_iso (Functor.isoWhiskerLeft C (intModHomologyIso i)).symm)
  · exact (ComplexTower.coe_coneHomologyToLim_apply
        ((intMod.{u}.mapHomologicalComplex c).mapCone s) j x n).trans
      ((congrFun (congrArg Subtype.val hxy) (op n)).trans
        (ComplexTower.coe_coneHomologyToLim_apply
          ((intMod.{u}.mapHomologicalComplex c).mapCone s) j y n).symm)

end HomologicalComplex
