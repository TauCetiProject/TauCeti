/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Module.Derived.Basic
public import TauCeti.CategoryTheory.DG.Yoneda
public import TauCeti.CategoryTheory.Localization.Bousfield.Colocal

/-!
# Derived DG Yoneda

Right representables are colocal for pointwise quasi-isomorphisms. Their derived maps
compute degree-zero cohomology of evaluation, and derived Yoneda is fully faithful.

## References

* B. Keller, *Deriving DG categories*, Sections 2–4.
-/

public section

noncomputable section

open CategoryTheory Opposite

namespace TauCeti.DGModule

universe v w

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]

/-- Right representable DG modules are colocal for pointwise quasi-isomorphisms. -/
theorem isColocal_representable (X : C) :
    (quasiIso R C).isColocal
      (DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))) := by
  intro M N f hf
  obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R M
  obtain ⟨N, rfl⟩ := DGHomotopyCategory.of_surjective R N
  obtain ⟨f, h, rfl⟩ := DGHomotopyCategory.exists_homOf_eq R f
  have := (homOf_mem_quasiIso_iff R f h).1 hf X
  rw [← funext (homologyMap_dgRepresentableHomIso_postcomp R X f h)]
  exact ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    ((dgRepresentableHomIso R X M.toEnrichedFunctor).hom ≫
      DGFunctor.evaluationChainMap R (op X) f h ≫
      (dgRepresentableHomIso R X N.toEnrichedFunctor).inv) 0)

namespace DerivedCategory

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

/-- Derived Yoneda sends a closed map to the localized class of postcomposition. -/
@[simp]
theorem yoneda_map_homOf {X Y : C} (f : DGHom R 0 X Y) (hf : f ∈ dgCycles R X Y) :
    (yoneda R).map (DGHomotopyCategory.homOf R f hf) =
      eqToHom (yoneda_obj_of R X) ≫
        (Q R C).map (DGHomotopyCategory.homOf R (dgPostcompHom R X Y 0 f)
          (dgYoneda_dgMap R f ▸ (dgYoneda R).dgMap_mem_dgCycles hf)) ≫
        eqToHom (yoneda_obj_of R Y).symm := by
  refine Eq.trans (b := (Q R C).map (DGHomotopyCategory.homOf R (dgPostcompHom R X Y 0 f)
    (dgYoneda_dgMap R f ▸ (dgYoneda R).dgMap_mem_dgCycles hf))) ?_ ?_
  · simp only [yoneda, Functor.comp_map, EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
    exact congrArg ((Q R C).map) (DGHomotopyCategory.homOf_congr R _ _ (dgYoneda_dgMap R f))
  · -- Both transports are identities since derived Yoneda sends each object to its
    -- localized representable by definition.
    exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)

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
private def representableHomologyEquivOnModule (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    ((yoneda R (C := C)).obj (DGHomotopyCategory.of R X) ⟶
      (Q R C).obj (DGHomotopyCategory.of R M)) ≃
      (M.toEnrichedFunctor.obj (op X)).homology 0 :=
  (representableHomEquiv R X (DGHomotopyCategory.of R M)).symm.trans
    ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).mapIso
      (dgRepresentableHomIso R X M.toEnrichedFunctor)).toLinearEquiv.toEquiv

/-- A homotopy class localized to the derived category evaluates by the degree-zero
cohomology of the DG Yoneda isomorphism. -/
private theorem representableHomologyEquivOnModule_eqToHom_comp_Q_map (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))
    (g : DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶
      DGHomotopyCategory.of R M) :
    representableHomologyEquivOnModule R X M (eqToHom (yoneda_obj_of R X) ≫ (Q R C).map g) =
      (HomologicalComplex.homologyMap (dgRepresentableHomIso R X M.toEnrichedFunctor).hom 0).hom
        g := by
  rw [← representableHomEquiv_apply]
  let e := (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (.up ℤ) 0).mapIso
    (dgRepresentableHomIso R X M.toEnrichedFunctor)
  exact congrArg e.hom.hom ((representableHomEquiv R X _).symm_apply_apply g)

/-- Postcomposition by a localized module map acts on derived maps from a representable by
the cohomology of its evaluated chain map. -/
private theorem representableHomologyEquivOnModule_comp_Q_map_homOf (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N)
    (g : (yoneda R (C := C)).obj (DGHomotopyCategory.of R X) ⟶
      (Q R C).obj (DGHomotopyCategory.of R M)) :
    representableHomologyEquivOnModule R X N (g ≫ (Q R C).map (DGHomotopyCategory.homOf R f hf)) =
      (HomologicalComplex.homologyMap (DGFunctor.evaluationChainMap R (op X) f hf) 0).hom
        (representableHomologyEquivOnModule R X M g) := by
  obtain ⟨g, rfl⟩ := (representableHomEquiv R X _).surjective g
  have h : representableHomEquiv R X _ (g ≫ DGHomotopyCategory.homOf R f hf) =
      representableHomEquiv R X _ g ≫ (Q R C).map (DGHomotopyCategory.homOf R f hf) := by
    simp only [representableHomEquiv_apply, Functor.map_comp, Category.assoc]
  rw [← h]
  simp only [representableHomEquiv_apply, representableHomologyEquivOnModule_eqToHom_comp_Q_map]
  rw [← homologyMap_dgRepresentableHomIso_postcomp R X f hf g]
  let eM := dgRepresentableHomIso R X M.toEnrichedFunctor
  let eN := dgRepresentableHomIso R X N.toEnrichedFunctor
  let k := DGFunctor.evaluationChainMap R (op X) f hf
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
  exact ModuleCat.hom_inv_apply (HomologicalComplex.homologyMapIso eN 0)
    ((HomologicalComplex.homologyMap k 0).hom ((HomologicalComplex.homologyMap eM.hom 0).hom g))

section Homology

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

private def representableHomologyIsoOnQApp (X : C) (M : HomotopyCategory R C) :
    ((yoneda R).obj (DGHomotopyCategory.of R X) ⟶ (Q R C).obj M) ≅
      ULift.{v + 1} (ToType ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).obj
        ((evaluation R X).obj ((Q R C).obj M)))) :=
  ((representableHomologyEquivOnModule R X M.obj).trans Equiv.ulift.symm).toIso ≪≫
    (forget (ModuleCat.{v} R) ⋙ uliftFunctor.{v + 1, v}).mapIso
      (evaluationHomologyObjIso R X 0 M.obj).symm

private theorem representableHomologyIsoOnQApp_hom_apply (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))
    (g : (yoneda R).obj (DGHomotopyCategory.of R X) ⟶
      (Q R C).obj (DGHomotopyCategory.of R M)) :
    (representableHomologyIsoOnQApp R X (DGHomotopyCategory.of R M)).hom g =
      ULift.up ((evaluationHomologyObjIso R X 0 M).inv.hom
        (representableHomologyEquivOnModule R X M g)) :=
  rfl

/-- The natural comparison after restricting both functors to the homotopy category. -/
private def representableHomologyIsoOnQ (X : C) :
    Q R C ⋙ coyoneda.obj (op ((yoneda R).obj (DGHomotopyCategory.of R X))) ≅
      Q R C ⋙ (evaluation R X ⋙ _root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0 ⋙
        forget (ModuleCat.{v} R) ⋙ uliftFunctor.{v + 1, v}) := by
  refine NatIso.ofComponents (representableHomologyIsoOnQApp R X) ?_
  intro M N f
  obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R M
  obtain ⟨N, rfl⟩ := DGHomotopyCategory.of_surjective R N
  obtain ⟨f, hf, rfl⟩ := DGHomotopyCategory.exists_homOf_eq R f
  refine ConcreteCategory.hom_ext _ _ fun g ↦ ?_
  simp only [types_comp_apply]
  rw [representableHomologyIsoOnQApp_hom_apply, representableHomologyIsoOnQApp_hom_apply]
  apply ULift.ext
  have h := (CommSq.vert_inv
    ⟨evaluationHomologyObjIso_hom_naturality_Q_map_homOf R X 0 f hf⟩).w
  exact (congrArg (evaluationHomologyObjIso R X 0 N).inv.hom
    (representableHomologyEquivOnModule_comp_Q_map_homOf R X f hf g)).trans
    (ConcreteCategory.congr_hom h (representableHomologyEquivOnModule R X M g))

/-- Maps from a derived representable form the functor given by degree-zero cohomology
of derived evaluation at its representing object. -/
def representableHomologyIso (X : C) :
    coyoneda.obj (op ((yoneda R).obj (DGHomotopyCategory.of R X))) ≅
      evaluation R X ⋙ _root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0 ⋙
        forget (ModuleCat.{v} R) ⋙ uliftFunctor.{v + 1, v} :=
  Localization.liftNatIso (Q R C) (quasiIso R C) _ _ _ _ (representableHomologyIsoOnQ R X)

/-- The homology of derived evaluation is corepresented by the corresponding derived
representable. -/
private def representableHomologyCorepresentableBy (X : C) :
    (evaluation R X ⋙ _root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0 ⋙
      forget (ModuleCat.{v} R)).CorepresentableBy ((yoneda R).obj (DGHomotopyCategory.of R X)) :=
  Functor.corepresentableByUliftFunctorEquiv
    (Functor.corepresentableByEquiv.symm (representableHomologyIso R X))

/-- Derived maps out of a representable compute degree-zero cohomology of derived evaluation. -/
def representableHomologyEquiv (X : C) (M : DerivedCategory R C) :
    ((yoneda R).obj (DGHomotopyCategory.of R X) ⟶ M) ≃
      ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).obj
        ((evaluation R X).obj M) : Type v) :=
  (representableHomologyCorepresentableBy R X).homEquiv

/-- The natural isomorphism applies the cohomology comparison and lifts the result
to the universe of derived morphisms. -/
@[simp]
theorem representableHomologyIso_hom_app_apply (X : C) (M : DerivedCategory R C)
    (g : (yoneda R).obj (DGHomotopyCategory.of R X) ⟶ M) :
    TypeCat.Hom.hom (X := (yoneda R).obj (DGHomotopyCategory.of R X) ⟶ M)
      (Y := ULift.{v + 1} (ToType ((_root_.DerivedCategory.homologyFunctor
        (ModuleCat.{v} R) 0).obj ((evaluation R X).obj M))))
      ((representableHomologyIso R X).hom.app M) g =
      ULift.up (representableHomologyEquiv R X M g) :=
  (rfl)

/-- The cohomology comparison intertwines postcomposition by any derived morphism. -/
theorem representableHomologyEquiv_comp (X : C) {M N : DerivedCategory R C} (f : M ⟶ N)
    (g : (yoneda R).obj (DGHomotopyCategory.of R X) ⟶ M) :
    representableHomologyEquiv R X N (g ≫ f) =
      ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).map
        ((evaluation R X).map f)).hom (representableHomologyEquiv R X M g) :=
  (representableHomologyCorepresentableBy R X).homEquiv_comp f g

/-- On a localized homotopy class, the comparison is induced by the DG Yoneda isomorphism. -/
theorem representableHomologyEquiv_eqToHom_comp_Q_map (X : C)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))
    (g : DGHomotopyCategory.of R (⟨dgRepresentable R X⟩ :
        DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶
      DGHomotopyCategory.of R M) :
    (evaluationHomologyObjIso R X 0 M).hom.hom
        (representableHomologyEquiv R X _ (eqToHom (yoneda_obj_of R X) ≫ (Q R C).map g)) =
      (HomologicalComplex.homologyMap (dgRepresentableHomIso R X M.toEnrichedFunctor).hom 0).hom
        g := by
  rw [← ULift.down_up (representableHomologyEquiv R X _ _),
    ← representableHomologyIso_hom_app_apply]
  simp only [representableHomologyIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  dsimp only [representableHomologyIsoOnQ, NatIso.ofComponents_hom_app]
  rw [representableHomologyIsoOnQApp_hom_apply, ULift.down_up, ModuleCat.hom_inv_apply,
    representableHomologyEquivOnModule_eqToHom_comp_Q_map]

/-- On a localized closed map, postcomposition under the comparison is the degree-zero
homology map of the evaluated cochain map. -/
theorem representableHomologyEquiv_comp_Q_map_homOf (X : C)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (f : DGHom R 0 M N) (hf : f ∈ dgCycles R M N)
    (g : (yoneda R).obj (DGHomotopyCategory.of R X) ⟶
      (Q R C).obj (DGHomotopyCategory.of R M)) :
    (evaluationHomologyObjIso R X 0 N).hom.hom
        (representableHomologyEquiv R X _ (g ≫ (Q R C).map (DGHomotopyCategory.homOf R f hf))) =
      (HomologicalComplex.homologyMap (DGFunctor.evaluationChainMap R (op X) f hf) 0).hom
        ((evaluationHomologyObjIso R X 0 M).hom.hom (representableHomologyEquiv R X _ g)) := by
  rw [representableHomologyEquiv_comp]
  have h := evaluationHomologyObjIso_hom_naturality_Q_map_homOf R X 0 f hf
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun k ↦ k.hom (representableHomologyEquiv R X _ g)) h

end Homology

/-- The derived Yoneda map is bijective on each Hom set. -/
private theorem yoneda_map_bijective (X Y : DGHomotopyCategory R C) :
    Function.Bijective ((yoneda R (C := C)).map : (X ⟶ Y) → _) := by
  obtain ⟨X, rfl⟩ := DGHomotopyCategory.of_surjective R X
  have hX : (quasiIso R C).isColocal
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
