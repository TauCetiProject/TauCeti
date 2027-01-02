/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Module.Derived.Action
public import TauCeti.CategoryTheory.DG.Module.Derived.Zero
public import TauCeti.CategoryTheory.DG.Module.Shift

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

namespace TauCeti

universe v

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

namespace DGModule

namespace DerivedCategory

open DGFunctor (shift)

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
  -- Evaluating the shifted functor gives the shifted complex by definition.
  exact (representableHomologyEquiv R X _).trans
    ((evaluationHomologyObjIso R X 0 (shift R M n) ≪≫ e).toLinearEquiv.toEquiv)

open DGHomotopyCategory

attribute [local instance] HasDerivedCategory.standard

/-- On any derived morphism, the shifted comparison applies derived Yoneda, then identifies
the cohomology of the evaluation using the homology shift isomorphism. -/
theorem representableShiftHomEquiv_apply (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) (n : ℤ)
    (g : (yoneda R).obj (of R X) ⟶ (Q R C).obj (of R (shift R M n))) :
    representableShiftHomEquiv R X M n g =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).shiftIso
        n 0 n (add_zero n)).app (M.toEnrichedFunctor.obj (op X))).hom.hom
        ((evaluationHomologyObjIso R X 0 (shift R M n)).hom.hom
          (representableHomologyEquiv R X _ g)) := by
  rfl

/-- On a localized class the comparison evaluates by DG Yoneda and shifts cohomology. -/
theorem representableShiftHomEquiv_eqToHom_comp_Q_map (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) (n : ℤ)
    (g : of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶ of R (shift R M n)) :
    representableShiftHomEquiv R X M n (eqToHom (yoneda_obj_of R X) ≫ (Q R C).map g) =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).shiftIso
        n 0 n (add_zero n)).app (M.toEnrichedFunctor.obj (op X))).hom.hom
        ((HomologicalComplex.homologyMap
          (dgRepresentableHomIso R X (shift R M n).toEnrichedFunctor).hom 0).hom g) := by
  rw [representableShiftHomEquiv_apply, representableHomologyEquiv_eqToHom_comp_Q_map]

/-- Postcomposition by a localized closed map acts by evaluation on degree-zero cohomology,
transported along the two shift isomorphisms. -/
theorem representableShiftHomEquiv_comp_Q_map_homOf (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)} (n : ℤ)
    (f : DGHom R 0 (shift R M n) (shift R N n)) (hf : f ∈ dgCycles R _ _)
    (g : (yoneda R).obj (of R X) ⟶ (Q R C).obj (of R (shift R M n))) :
    representableShiftHomEquiv R X N n (g ≫ (Q R C).map (homOf R f hf)) =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).shiftIso
        n 0 n (add_zero n)).app (N.toEnrichedFunctor.obj (op X))).hom.hom
        ((HomologicalComplex.homologyMap (DGFunctor.evaluationChainMap R (op X) f hf) 0).hom
          ((((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).shiftIso
            n 0 n (add_zero n)).app (M.toEnrichedFunctor.obj (op X))).inv.hom
            (representableShiftHomEquiv R X M n g))) := by
  rw [representableShiftHomEquiv_apply, representableShiftHomEquiv_apply,
    representableHomologyEquiv_comp_Q_map_homOf]
  -- The source of the shift isomorphism is definitionally H⁰ of the shifted value.
  erw [ModuleCat.inv_hom_apply]

/-- In every degree, precomposition by Yoneda corresponds to the right action on
cohomology, from the value at the target to the value at the source. -/
theorem representableShiftHomEquiv_precomp {X Y : C} (f : dgCycles R X Y)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) (n : ℤ)
    (g : (yoneda R).obj (of R Y) ⟶ (Q R C).obj (of R (shift R M n))) :
    representableShiftHomEquiv R X M n ((yoneda R).map (homOf R f.val f.property) ≫ g) =
      (HomologicalComplex.homologyMap (actionChainMap R M f) n).hom
        (representableShiftHomEquiv R Y M n g) := by
  let e := (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).shiftIso
    n 0 n (add_zero n)
  have h := evaluationMap_homologyMap_homOf R f.val f.property 0 (shift R M n)
  rw [actionChainMap_shift] at h
  have h' := e.hom.naturality (actionChainMap R M f)
  rw [representableShiftHomEquiv_apply, representableShiftHomEquiv_apply,
    representableHomologyEquiv_precomp]
  let x := representableHomologyEquiv R Y _ g
  let y := (evaluationHomologyObjIso R Y 0 (shift R M n)).hom.hom x
  have hx := congrArg (fun k ↦ k.hom x) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
  rw [hx]
  -- The shifted degree-zero homology functor computes to degree n homology.
  simpa only [Functor.comp_map, ModuleCat.hom_comp, LinearMap.comp_apply] using!
    congrArg (fun k ↦ k.hom y) h'

/-- The right representables detect vanishing in the derived category. Every derived object
has a module representative by `exists_Q_obj_of_eq`. -/
theorem isZero_Q_obj_iff_subsingleton_yoneda_shift
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    IsZero ((Q R C).obj (DGHomotopyCategory.of R M)) ↔
      ∀ (X : C) (n : ℤ), Subsingleton ((yoneda R).obj (DGHomotopyCategory.of R X) ⟶
        (Q R C).obj (DGHomotopyCategory.of R (shift R M n))) := by
  rw [isZero_iff_forall_isZero_evaluation_homology R]
  refine forall_congr' fun X ↦ forall_congr' fun n ↦ ?_
  rw [(representableShiftHomEquiv R X M n).subsingleton_congr,
    ← ModuleCat.isZero_iff_subsingleton]
  exact (evaluationHomologyObjIso R X n M).isZero_iff

end DerivedCategory

end DGModule

end TauCeti
