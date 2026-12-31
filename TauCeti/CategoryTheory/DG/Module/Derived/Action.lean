/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.CategoryTheory.DG.Module.Action
public import TauCeti.CategoryTheory.DG.Module.Derived.Yoneda

/-!
# The right action on derived evaluation

Evaluation of a right DG module varies contravariantly in the representing object of the
homotopy category. The action descends to the derived category of modules and agrees on
degree-zero cohomology with precomposition under derived Yoneda. In particular, endomorphisms
act on the right by precomposition, or equivalently on the left over the opposite algebra.

## References

* B. Keller, *Deriving DG categories*, Sections 2–4 and 8.
-/

public section

noncomputable section

open CategoryTheory Opposite

namespace TauCeti.DGModule.DerivedCategory

universe v w

variable (R : Type v) [CommRing R] {C : Type v} [DGCategory R C]
  [HasDerivedCategory.{w} (ModuleCat.{v} R)] {X Y : C}

private theorem actionOnQ_naturality (f : dgCycles R X Y)
    {M N : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)}
    (g : DGHom R 0 M N) (hg : g ∈ dgCycles R M N) :
    (evaluation R Y).map ((Q R C).map (DGHomotopyCategory.homOf R g hg)) ≫
      ((evaluationObjIso R Y N).hom ≫ _root_.DerivedCategory.Q.map (actionChainMap R N f) ≫
        (evaluationObjIso R X N).inv) =
    ((evaluationObjIso R Y M).hom ≫ _root_.DerivedCategory.Q.map (actionChainMap R M f) ≫
      (evaluationObjIso R X M).inv) ≫
        (evaluation R X).map ((Q R C).map (DGHomotopyCategory.homOf R g hg)) := by
  apply (cancel_mono (evaluationObjIso R X N).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    evaluationObjIso_hom_naturality_Q_map_homOf_assoc,
    evaluationObjIso_hom_naturality_Q_map_homOf, Iso.inv_hom_id_assoc,
    ← Functor.map_comp, actionChainMap_naturality]

private def actionOnQ (f : dgCycles R X Y) :
    Q R C ⋙ evaluation R Y ⟶ Q R C ⋙ evaluation R X where
  app M := (evaluationObjIso R Y M.obj).hom ≫
    _root_.DerivedCategory.Q.map (actionChainMap R M.obj f) ≫ (evaluationObjIso R X M.obj).inv
  naturality := by
    intro M N g
    obtain ⟨M, rfl⟩ := DGHomotopyCategory.of_surjective R M
    obtain ⟨N, rfl⟩ := DGHomotopyCategory.of_surjective R N
    obtain ⟨g, hg, rfl⟩ := DGHomotopyCategory.exists_homOf_eq R g
    exact actionOnQ_naturality R f g hg

private theorem actionOnQ_app (f : dgCycles R X Y)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (actionOnQ R f).app (DGHomotopyCategory.of R M) =
      (evaluationObjIso R Y M).hom ≫ _root_.DerivedCategory.Q.map (actionChainMap R M f) ≫
        (evaluationObjIso R X M).inv :=
  rfl

private def actionOfCycle (f : dgCycles R X Y) : evaluation R Y ⟶ evaluation R X :=
  Localization.liftNatTrans (Q R C) (quasiIso R C) _ _ _ _ (actionOnQ R f)

private theorem actionOfCycle_app (f : dgCycles R X Y)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (actionOfCycle R f).app ((Q R C).obj (DGHomotopyCategory.of R M)) =
      (evaluationObjIso R Y M).hom ≫ _root_.DerivedCategory.Q.map (actionChainMap R M f) ≫
        (evaluationObjIso R X M).inv := by
  simp only [actionOfCycle, Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id,
    actionOnQ_app]

private theorem actionOfCycle_eq {f g : dgCycles R X Y}
    (h : DGHomotopyCategory.homOf R f.val f.property =
      DGHomotopyCategory.homOf R g.val g.property) :
    actionOfCycle R f = actionOfCycle R g := by
  ext M
  obtain ⟨M, rfl⟩ := exists_Q_obj_of_eq R M
  obtain ⟨k⟩ := nonempty_homotopy_actionChainMap R M h
  rw [actionOfCycle_app, actionOfCycle_app,
    _root_.DerivedCategory.Q_map_eq_of_homotopy _ k]

open DGHomotopyCategory

/-- The right action of a homotopy class as a natural transformation of derived evaluations. -/
def evaluationMap (f : of R X ⟶ of R Y) : evaluation R Y ⟶ evaluation R X :=
  actionOfCycle R ⟨_, (exists_homOf_eq R f).choose_spec.choose⟩

/-- On a localized module, a closed arrow acts by its original chain map localized over R. -/
@[reassoc (attr := simp)]
theorem evaluationMap_app_homOf (f : DGHom R 0 X Y) (hf : f ∈ dgCycles R X Y)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (evaluationMap R (homOf R f hf)).app ((Q R C).obj (of R M)) ≫
        (evaluationObjIso R X M).hom =
      (evaluationObjIso R Y M).hom ≫
        _root_.DerivedCategory.Q.map (actionChainMap R M ⟨f, hf⟩) := by
  unfold evaluationMap
  rw [actionOfCycle_eq R (g := ⟨f, hf⟩)
    (exists_homOf_eq R (homOf R f hf)).choose_spec.choose_spec, actionOfCycle_app]
  simp

/-- The zero class acts by zero on derived evaluation. -/
@[simp]
theorem evaluationMap_zero : evaluationMap R (0 : of R X ⟶ of R Y) = 0 := by
  ext M
  obtain ⟨M, rfl⟩ := exists_Q_obj_of_eq R M
  apply (cancel_mono (evaluationObjIso R X M).hom).1
  have hc : (⟨0, (dgCycles R X Y).zero_mem⟩ : dgCycles R X Y) =
      0 := Subtype.ext rfl
  rw [← homOf_zero R X Y, evaluationMap_app_homOf, hc, actionChainMap_zero]
  simp

/-- The derived action preserves sums of homotopy classes. -/
@[simp]
theorem evaluationMap_add (f g : of R X ⟶ of R Y) :
    evaluationMap R (f + g) = evaluationMap R f + evaluationMap R g := by
  obtain ⟨f, hf, rfl⟩ := exists_homOf_eq R f
  obtain ⟨g, hg, rfl⟩ := exists_homOf_eq R g
  ext M
  obtain ⟨M, rfl⟩ := exists_Q_obj_of_eq R M
  apply (cancel_mono (evaluationObjIso R X M).hom).1
  have hc : (⟨f + g, (dgCycles R X Y).add_mem hf hg⟩ : dgCycles R X Y) =
      ⟨f, hf⟩ + ⟨g, hg⟩ := Subtype.ext rfl
  rw [← homOf_add, evaluationMap_app_homOf, hc, actionChainMap_add]
  simp [Preadditive.add_comp, Preadditive.comp_add]

/-- Negating a homotopy class negates its action on evaluation. -/
@[simp]
theorem evaluationMap_neg (f : of R X ⟶ of R Y) :
    evaluationMap R (-f) = -evaluationMap R f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← evaluationMap_add, neg_add_cancel, evaluationMap_zero]

/-- The derived action preserves scalar multiples of homotopy classes. -/
@[simp]
theorem evaluationMap_smul (r : R) (f : of R X ⟶ of R Y) :
    evaluationMap R (r • f) = r • evaluationMap R f := by
  obtain ⟨f, hf, rfl⟩ := exists_homOf_eq R f
  ext M
  obtain ⟨M, rfl⟩ := exists_Q_obj_of_eq R M
  apply (cancel_mono (evaluationObjIso R X M).hom).1
  have hc : (⟨r • f, (dgCycles R X Y).smul_mem r hf⟩ : dgCycles R X Y) =
      r • ⟨f, hf⟩ := Subtype.ext rfl
  rw [← homOf_smul, evaluationMap_app_homOf, hc, actionChainMap_smul]
  simp [Linear.smul_comp, Linear.comp_smul]

/-- Identity classes act trivially. -/
@[simp]
theorem evaluationMap_id (X : C) : evaluationMap R (𝟙 (of R X)) = 𝟙 (evaluation R X) := by
  ext M
  obtain ⟨M, rfl⟩ := exists_Q_obj_of_eq R M
  rw [← homOf_dgId]
  apply (cancel_mono (evaluationObjIso R X M).hom).1
  simp only [evaluationMap_app_homOf, actionChainMap_id,
    NatTrans.id_app, Category.id_comp]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Derived evaluation is contravariant in the representing object. -/
@[simp]
theorem evaluationMap_comp {Z : C} (f : of R X ⟶ of R Y) (g : of R Y ⟶ of R Z) :
    evaluationMap R (f ≫ g) = evaluationMap R g ≫ evaluationMap R f := by
  obtain ⟨f, hf, rfl⟩ := exists_homOf_eq R f
  obtain ⟨g, hg, rfl⟩ := exists_homOf_eq R g
  ext M
  obtain ⟨M, rfl⟩ := exists_Q_obj_of_eq R M
  rw [homOf_comp]
  apply (cancel_mono (evaluationObjIso R X M).hom).1
  simp only [NatTrans.comp_app, Category.assoc, evaluationMap_app_homOf,
    evaluationMap_app_homOf_assoc]
  rw [actionChainMap_comp R M f g hf hg, Functor.map_comp]

/-- Derived evaluation on a closed base arrow induces the original module action on
cohomology in every degree. -/
@[reassoc (attr := simp)]
theorem evaluationMap_homologyMap_homOf (f : DGHom R 0 X Y) (hf : f ∈ dgCycles R X Y)
    (n : ℤ) (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :
    (_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map
        ((evaluationMap R (homOf R f hf)).app ((Q R C).obj (of R M))) ≫
        (evaluationHomologyObjIso R X n M).hom =
      (evaluationHomologyObjIso R Y n M).hom ≫
        HomologicalComplex.homologyMap (actionChainMap R M ⟨f, hf⟩) n := by
  simp only [evaluationHomologyObjIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, evaluationMap_app_homOf, Functor.map_comp, Category.assoc,
    _root_.DerivedCategory.homologyFunctorFactors_hom_naturality]

private theorem precomp_on_module (f : DGHom R 0 X Y) (hf : f ∈ dgCycles R X Y)
    (M : DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ))
    (g : of R (⟨dgRepresentable R Y⟩ :
      DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶ of R M) :
    (evaluationHomologyObjIso R X 0 M).hom.hom
        (representableHomologyEquiv R X _ ((yoneda R).map (homOf R f hf) ≫
          representableHomEquiv R Y _ g)) =
      (HomologicalComplex.homologyMap (actionChainMap R M ⟨f, hf⟩) 0).hom
        ((evaluationHomologyObjIso R Y 0 M).hom.hom
          (representableHomologyEquiv R Y _ (representableHomEquiv R Y _ g))) := by
  rw [yoneda_map_homOf, representableHomEquiv_apply]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp, representableHomologyEquiv_eqToHom_comp_Q_map,
    representableHomologyEquiv_eqToHom_comp_Q_map]
  have h := congrArg (fun k ↦ HomologicalComplex.homologyMap k 0)
    (dgRepresentableHomIso_hom_precomp R M f hf)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have e := congrArg (fun k ↦ k.hom g) h
  -- A morphism g in H⁰ is an element of degree-zero homology of the DG Hom complex.
  erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    homologyMap_dgHomComplexPrecomp_apply] at e
  exact e

/-- Derived Yoneda is natural in the representing object. Precomposition by the derived
Yoneda image of a homotopy class is the right action on degree-zero cohomology. -/
theorem representableHomologyEquiv_precomp (f : of R X ⟶ of R Y) {M : DerivedCategory R C}
    (g : (yoneda R).obj (of R Y) ⟶ M) :
    representableHomologyEquiv R X M ((yoneda R).map f ≫ g) =
      ((_root_.DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).map
        ((evaluationMap R f).app M)).hom (representableHomologyEquiv R Y M g) := by
  obtain ⟨f, hf, rfl⟩ := exists_homOf_eq R f
  obtain ⟨M, rfl⟩ := exists_Q_obj_of_eq R M
  obtain ⟨g, rfl⟩ := (representableHomEquiv R Y _).surjective g
  apply (evaluationHomologyObjIso R X 0 M).toLinearEquiv.injective
  simp only [Iso.toLinearEquiv_apply]
  rw [precomp_on_module R f hf M g]
  have h := evaluationMap_homologyMap_homOf R f hf 0 M
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun k ↦ k.hom (representableHomologyEquiv R Y _ (representableHomEquiv R Y _ g)))
      h.symm

/-- The derived right module action, as a diagram of evaluation functors indexed by the
opposite homotopy category. -/
-- The map formula uses the object projection to type the evaluation transformation.
@[expose, simps -isSimp]
def evaluationFunctor (C : Type v) [DGCategory R C] :
    (DGHomotopyCategory R C)ᵒᵖ ⥤ DerivedCategory R C ⥤
      _root_.DerivedCategory (ModuleCat.{v} R) where
  obj X := evaluation R (underlying R X.unop)
  map {X Y} f := evaluationMap R (X := underlying R Y.unop) (Y := underlying R X.unop) f.unop
  map_id X := evaluationMap_id R (underlying R X.unop)
  map_comp {X Y Z} f g := evaluationMap_comp R (X := underlying R Z.unop)
    (Y := underlying R Y.unop) (Z := underlying R X.unop) g.unop f.unop

/-- At an object of the base DG category the diagram gives derived evaluation there. -/
@[simp]
theorem evaluationFunctor_obj_of (X : C) :
    (evaluationFunctor R C).obj (op (of R X)) = evaluation R X :=
  rfl

/-- The diagram acts on opposite homotopy classes by the derived right action. -/
@[simp]
theorem evaluationFunctor_map_op (f : of R X ⟶ of R Y) :
    (evaluationFunctor R C).map f.op = evaluationMap R f :=
  rfl

instance : (evaluationFunctor R C).Additive where
  map_add {X Y} f g := evaluationMap_add R (X := underlying R Y.unop)
    (Y := underlying R X.unop) f.unop g.unop

instance : (evaluationFunctor R C).Linear R where
  map_smul {X Y} f r := evaluationMap_smul R (X := underlying R Y.unop)
    (Y := underlying R X.unop) r f.unop

end TauCeti.DGModule.DerivedCategory
