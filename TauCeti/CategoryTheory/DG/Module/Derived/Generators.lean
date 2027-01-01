/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Module.Derived.Action
public import TauCeti.CategoryTheory.DG.Functor.Zero
public import TauCeti.CategoryTheory.DG.CochainComplex.Shift.Basic
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Localization.Predicate

/-!
# Representables detect vanishing of derived DG modules

For a small DG category, a right DG module vanishes in the derived category exactly when
every map from a representable to every shift of the module vanishes. We compute these groups
of maps as the cohomology of the values of the module. Shifts are taken on actual modules
by postcomposition with the signed DG shift of cochain complexes.

See B. Keller, *Deriving DG categories*, §4.2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped ZeroObject

namespace TauCeti

universe v u w

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

namespace DGModule

section Shift

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  {B : Type w} [DGCategory R B] (M : DGFunctor R Bᵒᵖ (CochainComplex A ℤ)) (n : ℤ)

/-- The shift of a right DG module, including the Koszul sign on homogeneous arrows. -/
abbrev shift : DGFunctor R Bᵒᵖ (CochainComplex A ℤ) :=
  ⟨M.toEnrichedFunctor.comp _ (CochainComplexDG.shiftFunctor R n)⟩

/-- On closed arrows of degree zero the shifted action is the ordinary shifted chain map. -/
@[simp]
theorem actionChainMap_shift {X Y : B} (f : dgCycles R X Y) :
    actionChainMap R (shift R M n) f = (actionChainMap R M f)⟦n⟧' := by
  apply CochainComplex.HomComplex.Cochain.ofHom_injective
  -- The shifted source and target compute to the shifts of the two values.
  erw [ofHom_actionChainMap, ← CochainComplexDG.dgMap_shiftFunctor_ofHom R,
    ofHom_actionChainMap]
  exact EnrichedFunctor.comp_dgMap _ _ _

end Shift

namespace DerivedCategory

instance : HasZeroObject (DerivedCategory R C) :=
  (Localization.isZero_obj (Q R C) (quasiIso R C) (isZero_zero _)).hasZeroObject

section Evaluation

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- A derived right DG module is zero precisely when all its derived evaluations are zero. -/
theorem isZero_iff_forall_isZero_evaluation_obj (M : DerivedCategory R C) :
    IsZero M ↔ ∀ X : C, IsZero ((evaluation R X).obj M) := by
  obtain ⟨N, rfl⟩ := exists_Q_obj_of_eq R M
  let f : DGHomotopyCategory.of R N ⟶ (0 : HomotopyCategory R C) := 0
  have hz := Localization.isZero_obj (Q R C) (quasiIso R C) (isZero_zero _)
  have he (X : C) : IsZero ((evaluation R X).obj ((Q R C).obj 0)) := by
    rw [← Functor.comp_obj, Q_comp_evaluation]
    exact (DGFunctor.homotopyEvaluation R (op X) ⋙ _root_.DerivedCategory.Qh).map_isZero
      (isZero_zero _)
  refine ⟨fun h X ↦ ?_, fun h ↦ ?_⟩
  · exact (he X).of_iso ((evaluation R X).mapIso (h.iso hz))
  · have hi : IsIso ((Q R C).map f) := by
      rw [isIso_Q_map_iff_mem_quasiIso, mem_quasiIso_iff]
      intro X
      apply (_root_.DerivedCategory.isIso_Qh_map_iff _).1
      exact (NatIso.isIso_map_iff (eqToIso (Q_comp_evaluation R X)) f).1
        ((h X).isIso (he X) _)
    exact hz.of_iso (asIso ((Q R C).map f))

/-- The cohomology of evaluations in all degrees detects zero objects. -/
theorem isZero_iff_forall_isZero_evaluation_homology (M : DerivedCategory R C) :
    IsZero M ↔ ∀ (X : C) (n : ℤ), IsZero
      ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
        ((evaluation R X).obj M)) := by
  simp only [isZero_iff_forall_isZero_evaluation_obj R M,
    _root_.DerivedCategory.isZero_iff_forall_isZero_homologyFunctor_obj]

end Evaluation

/-- Maps from a representable to a shifted right module compute the corresponding
cohomology of the module at the representing object. -/
def representableShiftHomEquiv (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) (n : ℤ) :
    ((yoneda R).obj (DGHomotopyCategory.of R X) ⟶
      (Q R C).obj (DGHomotopyCategory.of R (shift R M n))) ≃
      (M.toEnrichedFunctor.obj (op X)).homology n := by
  let := HasDerivedCategory.standard (ModuleCat.{v} R)
  let e := ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).shiftIso
    n 0 n (add_zero n)).app (M.toEnrichedFunctor.obj (op X))
  exact (representableHomologyEquiv R X _).trans
    ((evaluationHomologyObjIso R X 0 (shift R M n) ≪≫ e).toLinearEquiv.toEquiv)

open DGHomotopyCategory in
/-- In every degree, precomposition by Yoneda corresponds to the right action on
cohomology, from the value at the target to the value at the source. -/
theorem representableShiftHomEquiv_precomp {X Y : C} (f : dgCycles R X Y)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) (n : ℤ)
    (g : (yoneda R).obj (of R Y) ⟶ (Q R C).obj (of R (shift R M n))) :
    representableShiftHomEquiv R X M n ((yoneda R).map (homOf R f.val f.property) ≫ g) =
      (HomologicalComplex.homologyMap (actionChainMap R M f) n).hom
        (representableShiftHomEquiv R Y M n g) := by
  let := HasDerivedCategory.standard (ModuleCat.{v} R)
  let e := (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).shiftIso
    n 0 n (add_zero n)
  have h := evaluationMap_homologyMap_homOf R f.val f.property 0 (shift R M n)
  rw [actionChainMap_shift] at h
  have h' := e.hom.naturality (actionChainMap R M f)
  simp only [representableShiftHomEquiv, Equiv.trans_apply, representableHomologyEquiv_precomp]
  let x := representableHomologyEquiv R Y _ g
  let y := (evaluationHomologyObjIso R Y 0 (shift R M n)).hom.hom x
  exact (congrArg (fun k ↦ (e.hom.app (M.toEnrichedFunctor.obj (op X))).hom (k.hom x)) h).trans
    (congrArg (fun k ↦ k.hom y) h')

/-- The right representables detect vanishing in the derived category. Every derived object
has a module representative by `exists_Q_obj_of_eq`. -/
theorem isZero_Q_obj_iff_subsingleton_yoneda_shift
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    IsZero ((Q R C).obj (DGHomotopyCategory.of R M)) ↔
      ∀ (X : C) (n : ℤ), Subsingleton ((yoneda R).obj (DGHomotopyCategory.of R X) ⟶
        (Q R C).obj (DGHomotopyCategory.of R (shift R M n))) := by
  let := HasDerivedCategory.standard (ModuleCat.{v} R)
  rw [isZero_iff_forall_isZero_evaluation_homology R]
  refine forall_congr' fun X ↦ forall_congr' fun n ↦ ?_
  rw [(representableShiftHomEquiv R X M n).subsingleton_congr,
    ← ModuleCat.isZero_iff_subsingleton]
  exact (evaluationHomologyObjIso R X n M).isZero_iff

end DerivedCategory

end DGModule

end TauCeti
