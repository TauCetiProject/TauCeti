/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Basic
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Progenerator

/-!
# The progenerator equivalence for abelian categories

Let `C` be an abelian category with a progenerator `P` (`TauCeti.IsProgenerator P`), and write
`Γ = End P`. Because `C` is idempotent complete
(`CategoryTheory.Idempotents.isIdempotentComplete_of_abelian`)
and `proj C = add P` (`TauCeti.IsProgenerator.isProjective_eq_additiveClosure`), projectivization
(`TauCeti.projectivizationFunctor P`) already identifies `proj C` and `add P` with the category
`proj Γᵐᵒᵖ` of finitely generated projective right `Γ`-modules
(`TauCeti.IsProgenerator.projectiveEquivalence`).

Passing to cokernels extends `Hom(P, -)` to an equivalence on all of `C`:

* every object of `C` is a cokernel of a morphism in `add P`
  (`TauCeti.IsProgenerator.presented_additiveClosure_eq_top`);
* since `P` is projective, `Hom(P, -)` (`CategoryTheory.preadditiveCoyonedaObj P`) is exact and
  preserves finite colimits, so it sends every object with a presentation by `add P` to a cokernel
  of a morphism in `proj Γᵐᵒᵖ`, that is to a finitely presented `Γᵐᵒᵖ`-module
  (`TauCeti.finitePresentationModules_preadditiveCoyonedaObj_obj` and
  `TauCeti.IsProgenerator.finitePresentationModules_preadditiveCoyonedaObj_obj`);
* `Hom(P, -)` is fully faithful on `add P`-presented objects
  (`TauCeti.preadditiveCoyonedaObj_map_bijective_of_presented` and
  `TauCeti.IsProgenerator.preadditiveCoyonedaObj_map_bijective`), by lifting morphisms along
  presentations in `add P` and using projectivization there;
* every finitely presented `Γᵐᵒᵖ`-module is the cokernel of a morphism in `proj Γᵐᵒᵖ`, which lifts
  across projectivization to a morphism in `add P` whose cokernel realizes the module
  (`TauCeti.finitePresentationModules_le_essImage`, which holds whenever `C` is preadditive with
  finite biproducts and cokernels and `Hom(P, -)` preserves cokernels).

Thus `Hom(P, -)` restricts to an additive equivalence
`TauCeti.IsProgenerator.progeneratorEquivalence` between `C` and
`(TauCeti.finitePresentationModules (End P)ᵐᵒᵖ).FullSubcategory`, extending
`TauCeti.projectivizationFunctor P` on `add P` and `TauCeti.IsProgenerator.projectiveEquivalence`
on `proj C`. Coherence of `(End P)ᵐᵒᵖ` is deduced in
`TauCeti.CategoryTheory.Abelian.Progenerator.Coherent`.

## Main definitions

* `TauCeti.IsProgenerator.progeneratorFunctor`: `Hom(P, -)` from `C` to the finitely presented
  `(End P)ᵐᵒᵖ`-modules; it is an additive equivalence of categories.
* `TauCeti.IsProgenerator.progeneratorEquivalence`: the bundled equivalence between `C` and the
  finitely presented `(End P)ᵐᵒᵖ`-modules.
* `TauCeti.IsProgenerator.additiveClosureCompProgeneratorFunctorIso`: compatibility of
  `progeneratorFunctor` with `TauCeti.projectivizationFunctor P` on `add P`.
* `TauCeti.IsProgenerator.isProjectiveCompProgeneratorEquivalenceFunctorIso`: compatibility of
  `progeneratorEquivalence` with `TauCeti.IsProgenerator.projectiveEquivalence` on `proj C`.

## Main results

* `TauCeti.IsProgenerator.presented_additiveClosure_eq_top`: every object of `C` has a presentation
  in `add P`.
* `TauCeti.finitePresentationModules_preadditiveCoyonedaObj_obj`,
  `TauCeti.preadditiveCoyonedaObj_map_bijective_of_presented`,
  `TauCeti.IsProgenerator.finitePresentationModules_preadditiveCoyonedaObj_obj`,
  `TauCeti.IsProgenerator.preadditiveCoyonedaObj_map_bijective`, and
  `TauCeti.finitePresentationModules_le_essImage`: well-definedness, full
  faithfulness, and essential surjectivity of `Hom(P, -)` onto finitely presented right
  `End P`-modules.

## References

* Henning Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015),
  535–549, Proposition 2.3 and Proposition 3.10.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Section II.2.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- For an object `P` of a preadditive category `C` with finite biproducts and cokernels such that
`Hom(P, -)` preserves cokernels, every finitely presented `(End P)ᵐᵒᵖ`-module is isomorphic to
`Hom(P, X)` for some `X : C`. -/
theorem finitePresentationModules_le_essImage [HasCokernels C]
    (P : C) [∀ {X Y : C} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (preadditiveCoyonedaObj P)] :
    finitePresentationModules (End P)ᵐᵒᵖ ≤ (preadditiveCoyonedaObj P).essImage := by
  have : IsIdempotentComplete C := ⟨fun {X} p hp ↦ by
    have hpi : p ≫ cokernel.π (𝟙 X - p) = cokernel.π (𝟙 X - p) := by
      have hcond : cokernel.π (𝟙 X - p) - p ≫ cokernel.π (𝟙 X - p) = 0 := by
        simpa only [Preadditive.sub_comp, Category.id_comp] using cokernel.condition (𝟙 X - p)
      exact (sub_eq_zero.mp hcond).symm
    refine ⟨cokernel (𝟙 X - p), cokernel.desc (𝟙 X - p) p (by simp [hp]),
      cokernel.π (𝟙 X - p), (cancel_epi (cokernel.π (𝟙 X - p))).mp ?_, cokernel.π_desc _ _ _⟩
    rw [← Category.assoc, cokernel.π_desc, Category.comp_id]
    exact hpi⟩
  intro M hM
  rw [← presented_finiteProjectiveModules (End P)ᵐᵒᵖ] at hM
  obtain @⟨A₀, A₁, α, c, hc, hA₀, hA₁⟩ := hM
  let F := projectivizationFunctor P
  let iso (A : (finiteProjectiveModules (End P)ᵐᵒᵖ).FullSubcategory) :
      (preadditiveCoyonedaObj P).obj (F.objPreimage A).obj ≅ A.obj :=
    (projectivizationFunctorCompιIso (M := P)).symm.app (F.objPreimage A) ≪≫
      (finiteProjectiveModules (End P)ᵐᵒᵖ).ι.mapIso (F.objObjPreimageIso A)
  let Q₀ := F.objPreimage ⟨A₀, hA₀⟩
  let Q₁ := F.objPreimage ⟨A₁, hA₁⟩
  let e₀ : (preadditiveCoyonedaObj P).obj Q₀.obj ≅ A₀ := iso ⟨A₀, hA₀⟩
  let e₁ : (preadditiveCoyonedaObj P).obj Q₁.obj ≅ A₁ := iso ⟨A₁, hA₁⟩
  obtain ⟨u, hu⟩ := (TauCeti.preadditiveCoyonedaObj_map_bijective Q₀.property Q₁.obj).2
    (e₀.hom ≫ α ≫ e₁.inv)
  have hu' : (preadditiveCoyonedaObj P).map u ≫ e₁.hom = e₀.hom ≫ α := by
    rw [hu]
    simp [Category.assoc]
  refine ⟨cokernel u, ⟨?_⟩⟩
  exact PreservesCokernel.iso (preadditiveCoyonedaObj P) u ≪≫
    cokernel.mapIso _ α e₀ e₁ hu' ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso hc

/-- For an object `P` of a preadditive category `C` with finite biproducts such that `Hom(P, -)`
preserves cokernels, and any object `X` having a presentation by `add P`, `Hom(P, X)` is a finitely
presented `(End P)ᵐᵒᵖ`-module. -/
theorem finitePresentationModules_preadditiveCoyonedaObj_obj (P : C)
    [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (preadditiveCoyonedaObj P)]
    {X : C} (hX : (additiveClosure P).presented X) :
    finitePresentationModules (End P)ᵐᵒᵖ ((preadditiveCoyonedaObj P).obj X) := by
  rw [← presented_finiteProjectiveModules (End P)ᵐᵒᵖ]
  obtain @⟨Q₀, Q₁, u, c, hc, hQ₀, hQ₁⟩ := hX
  let hc' : IsColimit (CokernelCofork.ofπ c.π c.condition) :=
    IsColimit.ofIsoColimit hc (Cofork.ext (Iso.refl _))
  exact MorphismProperty.cokernels.of_isColimit ((preadditiveCoyonedaObj P).map u) _
    (isColimitCoforkMapOfIsColimit' (preadditiveCoyonedaObj P) c.condition hc')
    ⟨finiteProjectiveModules_preadditiveCoyonedaObj_obj hQ₀,
      finiteProjectiveModules_preadditiveCoyonedaObj_obj hQ₁⟩

/-- For a projective object `P` of a preadditive category `C` with finite biproducts and an object
`X` having a presentation by `add P`, `Hom(P, -)` is bijective on morphisms `X ⟶ Y` for any
object `Y` of `C`. -/
theorem preadditiveCoyonedaObj_map_bijective_of_presented {P : C} [Projective P] {X : C}
    (hX : (additiveClosure P).presented X) (Y : C) :
    Function.Bijective ((preadditiveCoyonedaObj P).map : (X ⟶ Y) → _) := by
  have := (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyonedaObj P).mp ‹_›
  obtain @⟨Q₀, Q₁, u, c, hc, hQ₀, hQ₁⟩ := hX
  have hepi : Epi c.π := Cofork.IsColimit.epi hc
  refine ⟨fun f g h ↦ (cancel_epi c.π).mp ?_, fun φ ↦ ?_⟩
  · exact (TauCeti.preadditiveCoyonedaObj_map_bijective hQ₁ Y).1 <| by
      simp only [Functor.map_comp, h]
  · obtain ⟨h, hh⟩ := (TauCeti.preadditiveCoyonedaObj_map_bijective hQ₁ Y).2
      ((preadditiveCoyonedaObj P).map c.π ≫ φ)
    have hzero : (preadditiveCoyonedaObj P).map u ≫ (preadditiveCoyonedaObj P).map c.π = 0 := by
      rw [← Functor.map_comp, CokernelCofork.condition, Functor.map_zero]
    have huh : u ≫ h = 0 := (TauCeti.preadditiveCoyonedaObj_map_bijective hQ₀ Y).1 <| by
      simp only [Functor.map_comp, hh, reassoc_of% hzero, Limits.zero_comp, Functor.map_zero]
    obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' hc h huh
    refine ⟨f, (cancel_epi ((preadditiveCoyonedaObj P).map c.π)).mp ?_⟩
    rw [← Functor.map_comp, hf, hh]

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

namespace IsProgenerator

variable {P : C}

/-! ### Presentations by `add P` -/

/-- In an abelian category with a progenerator `P`, every object is the cokernel of a morphism in
`add P`. -/
theorem presented_additiveClosure_eq_top (hP : IsProgenerator P) :
    (additiveClosure P).presented = ⊤ :=
  ObjectProperty.presented_eq_top hP.exists_epi_additiveClosure

/-- In an abelian category with a progenerator `P`, every object has a presentation by `add P`. -/
theorem presented_additiveClosure (hP : IsProgenerator P) (X : C) :
    (additiveClosure P).presented X :=
  hP.presented_additiveClosure_eq_top ▸ trivial

/-! ### Well-definedness and full faithfulness of `Hom(P, -)` -/

/-- For a progenerator `P` of an abelian category `C` and any object `X` of `C`, `Hom(P, X)` is a
finitely presented `(End P)ᵐᵒᵖ`-module. -/
theorem finitePresentationModules_preadditiveCoyonedaObj_obj (hP : IsProgenerator P) (X : C) :
    finitePresentationModules (End P)ᵐᵒᵖ ((preadditiveCoyonedaObj P).obj X) :=
  have := hP.projective
  TauCeti.finitePresentationModules_preadditiveCoyonedaObj_obj P (hP.presented_additiveClosure X)

private theorem faithful_preadditiveCoyonedaObj (hP : IsProgenerator P) :
    (preadditiveCoyonedaObj P).Faithful :=
  (isSeparator_iff_faithful_preadditiveCoyonedaObj P).mp hP.isSeparator

/-- For a progenerator `P` of an abelian category `C`, `Hom(P, -)` is bijective on morphisms
between arbitrary objects of `C`. -/
theorem preadditiveCoyonedaObj_map_bijective (hP : IsProgenerator P) (X Y : C) :
    Function.Bijective ((preadditiveCoyonedaObj P).map : (X ⟶ Y) → _) :=
  have := hP.projective
  TauCeti.preadditiveCoyonedaObj_map_bijective_of_presented (hP.presented_additiveClosure X) Y

/-! ### The progenerator equivalence -/

/-- For a progenerator `P` of an abelian category `C`, `Hom(P, -)` as a functor from `C` to the
finitely presented `(End P)ᵐᵒᵖ`-modules. -/
noncomputable def progeneratorFunctor (hP : IsProgenerator P) :
    C ⥤ (finitePresentationModules (End P)ᵐᵒᵖ).FullSubcategory :=
  (finitePresentationModules (End P)ᵐᵒᵖ).lift (preadditiveCoyonedaObj P)
    hP.finitePresentationModules_preadditiveCoyonedaObj_obj

/-- `hP.progeneratorFunctor` followed by the inclusion into `ModuleCat (End P)ᵐᵒᵖ` is
`Hom(P, -)`. -/
noncomputable def progeneratorFunctorCompιIso (hP : IsProgenerator P) :
    hP.progeneratorFunctor ⋙ (finitePresentationModules (End P)ᵐᵒᵖ).ι ≅ preadditiveCoyonedaObj P :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem progeneratorFunctor_obj_obj (hP : IsProgenerator P) (X : C) :
    (hP.progeneratorFunctor.obj X).obj = (preadditiveCoyonedaObj P).obj X :=
  (rfl)

@[simp]
theorem progeneratorFunctorCompιIso_hom_app (hP : IsProgenerator P) (X : C) :
    hP.progeneratorFunctorCompιIso.hom.app X = eqToHom (hP.progeneratorFunctor_obj_obj X) :=
  (rfl)

@[simp]
theorem progeneratorFunctorCompιIso_inv_app (hP : IsProgenerator P) (X : C) :
    hP.progeneratorFunctorCompιIso.inv.app X = eqToHom (hP.progeneratorFunctor_obj_obj X).symm :=
  (rfl)

/-- The action of `hP.progeneratorFunctor` on morphisms agrees with `Hom(P, -)` modulo the
comparison isomorphism `hP.progeneratorFunctorCompιIso`. -/
@[simp]
theorem progeneratorFunctor_map_hom (hP : IsProgenerator P) {X Y : C} (f : X ⟶ Y) :
    (hP.progeneratorFunctor.map f).hom =
      hP.progeneratorFunctorCompιIso.hom.app X ≫ (preadditiveCoyonedaObj P).map f ≫
        hP.progeneratorFunctorCompιIso.inv.app Y :=
  (NatIso.naturality_2 hP.progeneratorFunctorCompιIso f).symm

instance additive_progeneratorFunctor (hP : IsProgenerator P) :
    hP.progeneratorFunctor.Additive := by
  unfold progeneratorFunctor; infer_instance

instance full_progeneratorFunctor (hP : IsProgenerator P) : hP.progeneratorFunctor.Full :=
  have : (preadditiveCoyonedaObj P).Full :=
    { map_surjective := fun {X Y} φ ↦ (hP.preadditiveCoyonedaObj_map_bijective X Y).2 φ }
  by unfold progeneratorFunctor; infer_instance

instance faithful_progeneratorFunctor (hP : IsProgenerator P) :
    hP.progeneratorFunctor.Faithful :=
  have := hP.faithful_preadditiveCoyonedaObj
  by unfold progeneratorFunctor; infer_instance

/-- **The progenerator equivalence.** For a progenerator `P` of an abelian category `C`, `Hom(P, -)`
is an equivalence between `C` and the finitely presented right `End P`-modules. -/
instance isEquivalence_progeneratorFunctor (hP : IsProgenerator P) :
    hP.progeneratorFunctor.IsEquivalence :=
  have := hP.projective
  have : hP.progeneratorFunctor.EssSurj :=
    (ObjectProperty.essSurj_lift_iff _ _ _).mpr (TauCeti.finitePresentationModules_le_essImage P)
  { }

/-- **The progenerator equivalence**, bundled as an equivalence of categories
`C ≌ (finitePresentationModules (End P)ᵐᵒᵖ).FullSubcategory`. -/
noncomputable def progeneratorEquivalence (hP : IsProgenerator P) :
    C ≌ (finitePresentationModules (End P)ᵐᵒᵖ).FullSubcategory :=
  hP.progeneratorFunctor.asEquivalence

@[simp]
theorem progeneratorEquivalence_functor (hP : IsProgenerator P) :
    hP.progeneratorEquivalence.functor = hP.progeneratorFunctor :=
  (rfl)

/-- The action of `hP.progeneratorEquivalence.functor` on morphisms agrees with `Hom(P, -)` up
to the definitional identification of objects. -/
@[simp]
theorem progeneratorEquivalence_functor_map_hom (hP : IsProgenerator P) {X Y : C} (f : X ⟶ Y) :
    (hP.progeneratorEquivalence.functor.map f).hom =
      eqToHom (by simp) ≫ (preadditiveCoyonedaObj P).map f ≫ eqToHom (by simp) :=
  hP.progeneratorFunctor_map_hom f

instance additive_progeneratorEquivalence_functor (hP : IsProgenerator P) :
    hP.progeneratorEquivalence.functor.Additive := by
  rw [hP.progeneratorEquivalence_functor]
  infer_instance

/-- On `add P`, `hP.progeneratorFunctor` restricts to `TauCeti.projectivizationFunctor P` followed
by the inclusion of finitely generated projective modules into finitely presented modules. -/
noncomputable def additiveClosureCompProgeneratorFunctorIso (hP : IsProgenerator P) :
    (additiveClosure P).ι ⋙ hP.progeneratorFunctor ≅
      projectivizationFunctor P ⋙
        ObjectProperty.ιOfLE (finiteProjectiveModules_le_finitePresentationModules (End P)ᵐᵒᵖ) :=
  Functor.fullyFaithfulCancelRight (finitePresentationModules (End P)ᵐᵒᵖ).ι <|
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (additiveClosure P).ι hP.progeneratorFunctorCompιIso ≪≫
      (projectivizationFunctorCompιIso (M := P)).symm ≪≫
      Functor.isoWhiskerLeft (projectivizationFunctor P)
        (ObjectProperty.ιOfLECompιIso _).symm ≪≫
      (Functor.associator _ _ _).symm

@[simp]
theorem additiveClosureCompProgeneratorFunctorIso_hom_app (hP : IsProgenerator P)
    (X : (additiveClosure P).FullSubcategory) :
    (hP.additiveClosureCompProgeneratorFunctorIso.hom.app X).hom =
      eqToHom (by simp) := by
  rw [additiveClosureCompProgeneratorFunctorIso, Functor.fullyFaithfulCancelRight_hom_app,
    ← ObjectProperty.ι_map, Functor.map_preimage]
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.ιOfLE_obj_obj, Iso.trans_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, progeneratorFunctorCompιIso_hom_app,
    projectivizationFunctorCompιIso_inv_app, ObjectProperty.ιOfLECompιIso_inv_app,
    Functor.associator_inv_app, Category.comp_id, eqToHom_trans, progeneratorFunctor_obj_obj,
    projectivizationFunctor_obj_obj, eqToHom_naturality]

@[simp]
theorem additiveClosureCompProgeneratorFunctorIso_inv_app (hP : IsProgenerator P)
    (X : (additiveClosure P).FullSubcategory) :
    (hP.additiveClosureCompProgeneratorFunctorIso.inv.app X).hom =
      eqToHom (by simp) :=
  (Iso.inv_eq_inv
      ((finitePresentationModules (End P)ᵐᵒᵖ).ι.mapIso
        (hP.additiveClosureCompProgeneratorFunctorIso.app X))
      (eqToIso (by simp))).2
    (hP.additiveClosureCompProgeneratorFunctorIso_hom_app X)

/-- On `proj C`, `hP.progeneratorEquivalence.functor` restricts to
`hP.projectiveEquivalence.functor` followed by the inclusion of finitely generated projective
modules into finitely presented modules. -/
noncomputable def isProjectiveCompProgeneratorEquivalenceFunctorIso (hP : IsProgenerator P) :
    (isProjective C).ι ⋙ hP.progeneratorEquivalence.functor ≅
      hP.projectiveEquivalence.functor ⋙
        ObjectProperty.ιOfLE (finiteProjectiveModules_le_finitePresentationModules (End P)ᵐᵒᵖ) :=
  Functor.fullyFaithfulCancelRight (finitePresentationModules (End P)ᵐᵒᵖ).ι <|
    Functor.associator _ _ _ ≪≫
      eqToIso (congrArg (fun F ↦ (isProjective C).ι ⋙ F ⋙ _)
        hP.progeneratorEquivalence_functor) ≪≫
      Functor.isoWhiskerLeft (isProjective C).ι hP.progeneratorFunctorCompιIso ≪≫
      hP.projectiveEquivalenceCompιIso.symm ≪≫
      Functor.isoWhiskerLeft hP.projectiveEquivalence.functor
        (ObjectProperty.ιOfLECompιIso _).symm ≪≫
      (Functor.associator _ _ _).symm

@[simp]
theorem isProjectiveCompProgeneratorEquivalenceFunctorIso_hom_app (hP : IsProgenerator P)
    (X : (isProjective C).FullSubcategory) :
    (hP.isProjectiveCompProgeneratorEquivalenceFunctorIso.hom.app X).hom =
      eqToHom (by simp) := by
  rw [isProjectiveCompProgeneratorEquivalenceFunctorIso, Functor.fullyFaithfulCancelRight_hom_app,
    ← ObjectProperty.ι_map, Functor.map_preimage]
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.ιOfLE_obj_obj, Iso.trans_hom,
    eqToIso.hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, eqToHom_app, Functor.whiskerLeft_app,
    progeneratorFunctorCompιIso_hom_app, projectiveEquivalenceCompιIso_inv_app,
    ObjectProperty.ιOfLECompιIso_inv_app, Functor.associator_inv_app, Category.comp_id,
    eqToHom_trans, progeneratorEquivalence_functor, progeneratorFunctor_obj_obj,
    projectiveEquivalence_functor_obj_obj, eqToHom_naturality]

@[simp]
theorem isProjectiveCompProgeneratorEquivalenceFunctorIso_inv_app (hP : IsProgenerator P)
    (X : (isProjective C).FullSubcategory) :
    (hP.isProjectiveCompProgeneratorEquivalenceFunctorIso.inv.app X).hom =
      eqToHom (by simp) :=
  (Iso.inv_eq_inv
      ((finitePresentationModules (End P)ᵐᵒᵖ).ι.mapIso
        (hP.isProjectiveCompProgeneratorEquivalenceFunctorIso.app X))
      (eqToIso (by simp))).2
    (hP.isProjectiveCompProgeneratorEquivalenceFunctorIso_hom_app X)

end IsProgenerator

end Abelian

end TauCeti
