/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.CategoryTheory.DG.Module.Basic
public import TauCeti.CategoryTheory.DG.Yoneda
public import TauCeti.CategoryTheory.Localization.Bousfield.Colocal

/-!
# The derived category of right modules over a DG category

A right module is a DG functor from the opposite DG category to cochain complexes. We localize
the homotopy category of right modules at the pointwise quasi-isomorphisms. Evaluation at each
object descends to the ordinary derived category of complexes of modules over the ground ring.
These evaluation functors detect whether a homotopy class is a quasi-isomorphism. Since the
modules are contravariant, the value at an object of the original category is evaluation at its
opposite.

The DG Yoneda lemma identifies maps from a representable into a right module in the derived
category with degree-zero cohomology of that module at the representing object. In particular,
the functor sending an object to its derived representable is fully faithful on the homotopy
category of the original DG category.

## References

* B. Keller, *Deriving DG categories*, Sections 2–4.
-/

public section

noncomputable section

open CategoryTheory Opposite

namespace TauCeti.DGModule

universe v w

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

open CochainComplex.HomComplex

/-- The comparison with evaluation intertwines postcomposition by a closed module map. -/
private theorem homologyMap_evaluation_postcomp (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N) :
    let eM := dgRepresentableHomIso R X M.toEnrichedFunctor
    let eN := dgRepresentableHomIso R X N.toEnrichedFunctor
    ∀ g : DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶
        DGHomotopyCategory.of R M,
      (HomologicalComplex.homologyMap
        (eM.hom ≫ evaluationChainMap R X f hf ≫ eN.inv) 0).hom g =
        g ≫ DGHomotopyCategory.homOf R f hf := by
  dsimp only
  intro g
  obtain ⟨g, hg, rfl⟩ := DGHomotopyCategory.exists_homOf_eq R g
  rw [DGHomotopyCategory.homOf_comp, DGHomotopyCategory.homOf_def,
    homologyMap_dgHomotopyClass, DGHomotopyCategory.homOf_def]
  congr 1
  let eN := dgRepresentableHomIso R X N.toEnrichedFunctor
  apply (ModuleCat.mono_iff_injective
    ((dgRepresentableHomIso R X N.toEnrichedFunctor).hom.f 0)).1 inferInstance
  have hcomp := DGFunctor.dgApp_dgComp R g f (zero_add 0) (op X)
  rw [dgComp_degree_zero_right, ← ofHom_evaluationChainMap R X f hf] at hcomp
  have hvalue :
      dgRepresentableHomEquiv R X N.toEnrichedFunctor 0 (dgCompZero R g f) =
        (evaluationChainMap R X f hf).f 0
          (dgRepresentableHomEquiv R X M.toEnrichedFunctor 0 g) := by
    rw [dgRepresentableHomEquiv_apply, dgCompZero_def, hcomp,
      Cochain.comp_v _ _ (zero_add 0) 0 0 0 (zero_add 0) (zero_add 0),
      Cochain.ofHom_v, ModuleCat.hom_comp]
    exact congrArg ((evaluationChainMap R X f hf).f 0)
      (dgRepresentableHomEquiv_apply R X M.toEnrichedFunctor g).symm
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, dgRepresentableHomIso_hom_f_apply,
    hvalue]
  simpa only [eN, HomologicalComplex.Hom.isoApp_hom, HomologicalComplex.Hom.isoApp_inv,
    dgRepresentableHomIso_hom_f_apply] using
    ModuleCat.hom_inv_apply (HomologicalComplex.Hom.isoApp eN 0)
      ((evaluationChainMap R X f hf).f 0 (dgRepresentableHomEquiv R X M.toEnrichedFunctor 0 g))

/-- Right representable DG modules are colocal for pointwise quasi-isomorphisms. -/
theorem isColocal_representable (X : C) :
    (quasiIsos R C).isColocal
      (DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))) := by
  intro M N f hf
  obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R M
  obtain ⟨N, rfl⟩ := DGHomotopyCategory.of_surjective R N
  obtain ⟨f, h, rfl⟩ := DGHomotopyCategory.exists_homOf_eq R f
  have := (quasiIsos_homOf_iff R f h).1 hf X
  rw [← funext (homologyMap_evaluation_postcomp R X f h)]
  exact ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    ((dgRepresentableHomIso R X M.toEnrichedFunctor).hom ≫ evaluationChainMap R X f h ≫
      (dgRepresentableHomIso R X N.toEnrichedFunctor).inv) 0)

/-- The derived category of a small DG category, obtained by inverting the pointwise
quasi-isomorphisms of right DG modules in their homotopy category. -/
abbrev DerivedCategory (C : Type v) [DGCategory R C] := (quasiIsos R C).Localization

namespace DerivedCategory

/-- The localization functor from the homotopy category of right DG modules. -/
abbrev Q (C : Type v) [DGCategory R C] : HomotopyCategory R C ⥤ DerivedCategory R C :=
  (quasiIsos R C).Q

section Evaluation

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- Evaluation of a right DG module at an object, with values in the derived category of the
base ring. -/
def evaluation (X : C) :
    DerivedCategory R C ⥤ _root_.DerivedCategory (ModuleCat.{v} R) :=
  Localization.Construction.lift (DGModule.evaluation R X ⋙ _root_.DerivedCategory.Qh)
    (fun _ _ f hf ↦ (_root_.DerivedCategory.isIso_Qh_map_iff _).2 ((quasiIsos_iff R f).1 hf X))

/-- Derived evaluation on a homotopy class is evaluation followed by localization of
complexes. -/
@[simp]
theorem Q_comp_evaluation (X : C) :
    Q R C ⋙ evaluation R X = DGModule.evaluation R X ⋙ _root_.DerivedCategory.Qh :=
  Localization.Construction.fac _ _

end Evaluation

/-- Localization inverts exactly the pointwise quasi-isomorphisms of right DG modules. -/
@[simp]
theorem isIso_Q_map_iff {M N : HomotopyCategory R C} (f : M ⟶ N) :
    IsIso ((Q R C).map f) ↔ quasiIsos R C f := by
  refine ⟨fun hf ↦ (quasiIsos_iff R f).2 fun X ↦ ?_, Localization.inverts _ _ f⟩
  let := HasDerivedCategory.standard (ModuleCat.{v} R)
  apply (_root_.DerivedCategory.isIso_Qh_map_iff _).1
  exact (NatIso.isIso_map_iff (eqToIso (Q_comp_evaluation R X)) f).1
    ((evaluation R X).map_isIso ((Q R C).map f))

/-- The functor from the homotopy category of a DG category that sends an object to its
representable right module in the derived category. -/
def yoneda : DGHomotopyCategory R C ⥤ DerivedCategory R C :=
  (dgYoneda R).mapDGHomotopyCategory ⋙ Q R C

/-- Derived Yoneda is DG Yoneda on homotopy categories followed by localization. -/
theorem yoneda_def :
    yoneda R (C := C) = (dgYoneda R).mapDGHomotopyCategory ⋙ Q R C := by
  unfold yoneda
  rfl

/-- On objects, derived Yoneda is the localization of the ordinary DG representable. -/
@[simp]
theorem yoneda_obj_of (X : C) :
    (yoneda R (C := C)).obj (DGHomotopyCategory.of R X) =
      (Q R C).obj (DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))) := by
  simp only [yoneda, Functor.comp_obj, EnrichedFunctor.mapDGHomotopyCategory_obj_of, dgYoneda_obj]

/-- Maps from a representable module in the derived category are computed in the homotopy
category of modules. -/
def representableHomEquiv (X : C) (M : HomotopyCategory R C) :
    (DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶ M) ≃
      ((yoneda R (C := C)).obj (DGHomotopyCategory.of R X) ⟶ (Q R C).obj M) :=
  (Equiv.ofBijective _ ((Q R C).map_bijective_of_isColocal
    (isColocal_representable R X))).trans
    (Iso.homCongr (eqToIso (yoneda_obj_of R X).symm) (Iso.refl _))

/-- The comparison from homotopy to derived maps is induced by the localization functor. -/
@[simp]
theorem representableHomEquiv_apply (X : C) (M : HomotopyCategory R C)
    (g : DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶ M) :
    representableHomEquiv R X M g =
      eqToHom (yoneda_obj_of R X) ≫ (Q R C).map g := by
  simp [representableHomEquiv, Iso.homCongr]

/-- Derived maps out of a representable are the degree-zero cohomology of evaluation at its
representing object. -/
def representableHomologyEquiv (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    ((yoneda R (C := C)).obj (DGHomotopyCategory.of R X) ⟶
      (Q R C).obj (DGHomotopyCategory.of R M)) ≃
      (M.toEnrichedFunctor.obj (op X)).homology 0 :=
  (representableHomEquiv R X (DGHomotopyCategory.of R M)).symm.trans
    ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).mapIso
      (dgRepresentableHomIso R X M.toEnrichedFunctor)).toLinearEquiv.toEquiv

/-- A homotopy class localized to the derived category evaluates by the degree-zero
cohomology of the DG Yoneda isomorphism. -/
@[simp]
theorem representableHomologyEquiv_Q_map (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))
    (g : DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶
      DGHomotopyCategory.of R M) :
    representableHomologyEquiv R X M (eqToHom (yoneda_obj_of R X) ≫ (Q R C).map g) =
      (HomologicalComplex.homologyMap (dgRepresentableHomIso R X M.toEnrichedFunctor).hom 0).hom
        g := by
  rw [← representableHomEquiv_apply]
  let e := (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).mapIso
    (dgRepresentableHomIso R X M.toEnrichedFunctor)
  exact congrArg e.hom.hom ((representableHomEquiv R X _).symm_apply_apply g)

/-- Postcomposition by a localized module map acts on derived maps from a representable by
the cohomology of its evaluated chain map. -/
theorem representableHomologyEquiv_comp_Q_map_homOf (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N)
    (g : (yoneda R (C := C)).obj (DGHomotopyCategory.of R X) ⟶
      (Q R C).obj (DGHomotopyCategory.of R M)) :
    representableHomologyEquiv R X N (g ≫ (Q R C).map (DGHomotopyCategory.homOf R f hf)) =
      (HomologicalComplex.homologyMap (evaluationChainMap R X f hf) 0).hom
        (representableHomologyEquiv R X M g) := by
  obtain ⟨g, rfl⟩ := (representableHomEquiv R X _).surjective g
  have h : representableHomEquiv R X _ (g ≫ DGHomotopyCategory.homOf R f hf) =
      representableHomEquiv R X _ g ≫ (Q R C).map (DGHomotopyCategory.homOf R f hf) := by
    simp only [representableHomEquiv_apply, Functor.map_comp, Category.assoc]
  rw [← h]
  simp only [representableHomEquiv_apply, representableHomologyEquiv_Q_map]
  rw [← homologyMap_evaluation_postcomp R X f hf]
  let eM := dgRepresentableHomIso R X M.toEnrichedFunctor
  let eN := dgRepresentableHomIso R X N.toEnrichedFunctor
  let k := evaluationChainMap R X f hf
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
  exact ModuleCat.hom_inv_apply (HomologicalComplex.homologyMapIso eN 0)
    ((HomologicalComplex.homologyMap k 0).hom ((HomologicalComplex.homologyMap eM.hom 0).hom g))

/-- The derived Yoneda map is bijective on each Hom set. -/
theorem yoneda_map_bijective (X Y : DGHomotopyCategory R C) :
    Function.Bijective ((yoneda R (C := C)).map : (X ⟶ Y) → _) := by
  obtain ⟨X, rfl⟩ := DGHomotopyCategory.of_surjective R X
  have hX : (quasiIsos R C).isColocal
      ((dgYoneda R).mapDGHomotopyCategory.obj (DGHomotopyCategory.of R X)) := by
    simpa only [EnrichedFunctor.mapDGHomotopyCategory_obj_of, dgYoneda_obj] using
      isColocal_representable R X
  exact ((Q R C).map_bijective_of_isColocal hX).comp
    ((isQuasiFullyFaithful_dgYoneda R).mapDGHomotopyCategory_map_bijective _ Y)

instance : (yoneda R (C := C)).Full :=
  ⟨fun {_ _} ↦ (yoneda_map_bijective R _ _).2⟩

instance : (yoneda R (C := C)).Faithful :=
  ⟨fun {_ _} ↦ (yoneda_map_bijective R _ _).1⟩

end DerivedCategory

end TauCeti.DGModule
