/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.RestrictedYoneda
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj
public import TauCeti.CategoryTheory.Preadditive.ModCat.UnderlyingPresheaf
public import TauCeti.CategoryTheory.Presentable.FinitelyAccessible
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Presentable.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Ind
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lazard
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Restriction
import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable

/-!
# Crawley-Boevey's representation theorem for finitely accessible additive categories

For an essentially small preadditive category `C`, the full subcategory of flat modules
`(TauCeti.ModCat.flat C).FullSubcategory` is finitely accessible, with finitely presentable
objects equal to `TauCeti.ModCat.proj C` (equivalently, retracts of representables when `C`
has finite biproducts).

Conversely, every finitely accessible additive category `𝒜` is equivalent to the category of
flat modules over its full subcategory `TauCeti.FinitelyPresented 𝒜` of finitely presentable
objects, yielding a two-way characterization of finitely accessible additive categories.

## Main results

* `TauCeti.ModCat.instIsFinitelyAccessibleCategoryFlat`: `(ModCat.flat C).FullSubcategory` is
  finitely accessible for essentially small preadditive `C`.
* `TauCeti.ModCat.isFinitelyPresentable_flat_iff_proj`: finitely presentable objects of
  `Flat(C)` are the finitely generated projective modules `proj C`.
* `TauCeti.ModCat.isFinitelyPresentable_flat_iff`: over additive `C`, finitely presentable
  objects of `Flat(C)` are retracts of representables.
* `TauCeti.nonempty_restrictedYonedaEquivFlat`: Crawley-Boevey's representation theorem
  `𝒜 ≌ Flat(fp(𝒜))`.
* `TauCeti.isFinitelyAccessibleCategory_iff_nonempty_equiv_flat`: an additive category is
  finitely accessible if and only if it is equivalent to `Flat(C)` for a small additive `C`.

## References

* W. Crawley-Boevey, *Locally finitely presented additive categories*, Comm. Algebra 22(5)
  (1994), 1641–1674, §1.4, Theorem (1)–(2), p. 1647.
* S. Crivei, M. Prest, and B. Torrecillas, *Covers in finitely accessible categories*,
  Proc. Amer. Math. Soc. 138(4) (2010), 1213–1221, §1, p. 1214.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Cardinal

attribute [local instance] fact_isRegular_aleph0

namespace TauCeti.ModCat

section Converse

variable {C : Type u} [Category.{v} C] [Preadditive C]

private instance : HasFilteredColimitsOfSize.{v, v} (flat.{v} C).FullSubcategory where
  HasColimitsOfShape J _ _ :=
    have : (flat.{v} C).IsClosedUnderColimitsOfShape J := inferInstance
    inferInstance

private instance (J : Type v) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (flat.{v} C).ι := by
  have : (flat.{v} C).IsClosedUnderColimitsOfShape J := inferInstance
  infer_instance

private lemma flat_of_isFiniteFree {F : ModCat.{v} C} (hF : isFiniteFree C F) : F.Flat := by
  obtain ⟨n, Y, ⟨e⟩⟩ := isFiniteFree_def.mp hF
  have : (∐ fun j : Fin n ↦ (yoneda C).obj (Y j)).Flat :=
    (flat.{v} C).prop_coproduct fun j ↦ flat_yoneda_obj (Y j)
  exact Flat.of_iso e.symm

private lemma isFinitelyPresentable_of_obj {F : (flat.{v} C).FullSubcategory}
    (hF : IsFinitelyPresentable.{v} F.obj) : IsFinitelyPresentable.{v} F := by
  have hpres : PreservesFilteredColimitsOfSize.{v, v} (coyoneda.obj (op F.obj)) :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mp hF
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ ↦ ?_⟩
  let e : coyoneda.obj (op F) ≅ (flat.{v} C).ι ⋙ coyoneda.obj (op F.obj) :=
    NatIso.ofComponents (fun G ↦ Equiv.toIso (ObjectProperty.fullyFaithfulι _).homEquiv)
      (fun _ ↦ rfl)
  have : PreservesColimitsOfShape J (coyoneda.obj (op F.obj)) :=
    hpres.preserves_filtered_colimits J
  exact preservesColimitsOfShape_of_natIso e.symm

private abbrev finiteFreeInFlat (C : Type u) [Category.{v} C] [Preadditive C] :
    ObjectProperty (flat.{v} C).FullSubcategory :=
  (isFiniteFree C).inverseImage (flat.{v} C).ι

private instance [EssentiallySmall.{v} C] :
    ObjectProperty.EssentiallySmall.{v} (finiteFreeInFlat C) := by
  let e := equivSmallModel.{v} C
  let P := ObjectProperty.ofObj fun X : Σ n : ℕ, Fin n → SmallModel.{v} C ↦
    ObjectProperty.FullSubcategory.mk (P := flat.{v} C)
      (∐ fun j ↦ (yoneda C).obj (e.inverse.obj (X.2 j)))
      ((flat.{v} C).prop_coproduct fun j ↦ flat_yoneda_obj _)
  refine ⟨P, inferInstance, fun F hF ↦ ?_⟩
  obtain ⟨n, X, ⟨hX⟩⟩ := isFiniteFree_def.mp hF
  refine ⟨_, ⟨⟨n, e.functor.obj ∘ X⟩⟩, ⟨ObjectProperty.isoMk _ (hX ≪≫ ?_)⟩⟩
  exact Sigma.mapIso fun j ↦ (yoneda C).mapIso (e.unitIso.app (X j))

private lemma isCardinalFilteredGenerator_finiteFreeInFlat [EssentiallySmall.{v} C] :
    (finiteFreeInFlat C).IsCardinalFilteredGenerator (ℵ₀ : Cardinal.{v}) where
  le_isCardinalPresentable := by
    intro F hF
    exact isFinitelyPresentable_of_obj (isFinitelyPresentable_of_isFiniteFree hF)
  exists_colimitsOfShape F := by
    have : F.obj.Flat := F.property
    obtain ⟨J, _, _, p, hp⟩ := Flat.ind_isFiniteFree (F := F.obj)
    refine ⟨J, inferInstance, (isCardinalFiltered_aleph0_iff J).mpr inferInstance, ⟨?_⟩⟩
    let D : J ⥤ (flat.{v} C).FullSubcategory :=
      ObjectProperty.lift (flat.{v} C) p.diag fun j ↦ flat_of_isFiniteFree (hp j)
    let ι : D ⟶ (Functor.const J).obj F :=
      { app j := ObjectProperty.homMk (p.ι.app j)
        naturality i j f := ObjectProperty.hom_ext _ (p.ι.naturality f) }
    exact
      { diag := D
        ι := ι
        isColimit := isColimitOfReflects (flat.{v} C).ι p.isColimit
        prop_diag_obj j := hp j }

/-- For an essentially small preadditive category `C`, the full subcategory of flat modules
is finitely accessible. -/
instance instIsFinitelyAccessibleCategoryFlat [EssentiallySmall.{v} C] :
    IsFinitelyAccessibleCategory.{v} (flat.{v} C).FullSubcategory where
  toHasCardinalFilteredGenerator :=
    (isCardinalFilteredGenerator_finiteFreeInFlat (C := C)).hasCardinalFilteredGenerator
  toHasCardinalFilteredColimits :=
    HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mpr inferInstance

/-- Over an essentially small preadditive category, the finitely presentable objects of
`Flat(C)` are precisely the finitely generated projective modules `proj C`. -/
theorem isFinitelyPresentable_flat_iff_proj [EssentiallySmall.{v} C]
    (F : (flat.{v} C).FullSubcategory) :
    IsFinitelyPresentable.{v} F ↔ proj C F.obj := by
  have h := (isCardinalFilteredGenerator_finiteFreeInFlat (C := C)).isPresentable_eq_retractClosure
  have hmem : IsFinitelyPresentable.{v} F ↔ (finiteFreeInFlat C).retractClosure F := by
    change isCardinalPresentable (flat.{v} C).FullSubcategory (ℵ₀ : Cardinal.{v}) F ↔ _
    rw [h]
  rw [hmem, proj_iff_exists_retract_finiteFree]
  constructor
  · rintro ⟨G, hG, ⟨r⟩⟩
    exact ⟨G.obj, hG, ⟨r.map (flat.{v} C).ι⟩⟩
  · rintro ⟨G, hG, ⟨r⟩⟩
    have : G.Flat := flat_of_isFiniteFree hG
    exact ⟨⟨G, inferInstance⟩, hG,
      ⟨{ i := ObjectProperty.homMk r.i
         r := ObjectProperty.homMk r.r
         retract := ObjectProperty.hom_ext _ r.retract }⟩⟩

/-- Over an essentially small additive category, the finitely presentable objects of `Flat(C)`
are precisely the retracts of representable modules. -/
theorem isFinitelyPresentable_flat_iff [EssentiallySmall.{v} C] [HasFiniteBiproducts C]
    (F : (flat.{v} C).FullSubcategory) :
    IsFinitelyPresentable.{v} F ↔ ∃ X : C, Nonempty (Retract F.obj ((yoneda C).obj X)) := by
  rw [isFinitelyPresentable_flat_iff_proj, proj_iff_exists_retract_finiteFree]
  constructor
  · rintro ⟨G, hG, ⟨r⟩⟩
    obtain ⟨n, Y, ⟨e⟩⟩ := isFiniteFree_iff_exists_iso_biproduct.mp hG
    let iso : G ≅ (yoneda C).obj (⨁ Y) := e ≪≫ ((yoneda C).mapBiproduct Y).symm
    exact ⟨⨁ Y, ⟨r.trans iso.retract⟩⟩
  · rintro ⟨X, ⟨r⟩⟩
    exact ⟨(yoneda C).obj X, isFiniteFree_yoneda_obj X, ⟨r⟩⟩

end Converse

end TauCeti.ModCat

namespace TauCeti

section Representation

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [HasFiniteBiproducts 𝒜]

/-- The full subcategory of finitely presentable objects of an additive category has finite
biproducts. -/
instance : HasFiniteBiproducts (FinitelyPresented.{w} 𝒜) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

variable (𝒜)

@[instance_reducible]
private noncomputable def smallModelPreadditive [IsFinitelyAccessibleCategory.{w} 𝒜] :
    Preadditive (SmallModel.{w} (FinitelyPresented.{w} 𝒜)) :=
  Preadditive.ofFullyFaithful
    (equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).symm.fullyFaithfulFunctor

private lemma smallModelHasFiniteBiproducts [IsFinitelyAccessibleCategory.{w} 𝒜] :
    letI := smallModelPreadditive.{w} 𝒜
    HasFiniteBiproducts (SmallModel.{w} (FinitelyPresented.{w} 𝒜)) := by
  let _ := smallModelPreadditive.{w} 𝒜
  have : HasFiniteCoproducts (SmallModel.{w} (FinitelyPresented.{w} 𝒜)) :=
    ⟨fun n ↦ Adjunction.hasColimitsOfShape_of_equivalence
      (equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).inverse⟩
  exact HasFiniteBiproducts.of_hasFiniteCoproducts

/-- Crawley-Boevey's representation equivalence `𝒜 ≌ Flat(fp(𝒜))` for a finitely accessible
additive category `𝒜`. -/
noncomputable def restrictedYonedaEquivFlat [IsFinitelyAccessibleCategory.{w} 𝒜] :
    𝒜 ≌ (ModCat.flat.{w} (FinitelyPresented.{w} 𝒜)).FullSubcategory := by
  letI := smallModelPreadditive.{w} 𝒜
  haveI := smallModelHasFiniteBiproducts.{w} 𝒜
  let eSmall := (equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).symm
  haveI : eSmall.functor.Additive := eSmall.fullyFaithfulFunctor.additive_ofFullyFaithful
  exact (equivIndFinitelyPresented.{w} 𝒜).trans
    ((ModCat.flatEquivInd (SmallModel.{w} (FinitelyPresented.{w} 𝒜))).symm.trans
      eSmall.restrictFlat.symm)

private noncomputable def restrictedShrinkYonedaWhiskeringIso [IsFinitelyAccessibleCategory.{w} 𝒜] :
    Presheaf.restrictedShrinkYoneda.{w}
        ((equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).inverse ⋙
          (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι) ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).op.functor ≅
      Presheaf.restrictedShrinkYoneda.{w}
        (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι :=
  let e := equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)
  let hComp : e.functor ⋙ e.inverse ⋙ (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι ≅
      (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.unitIso.symm _ ≪≫
      Functor.leftUnitor _
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft shrinkYoneda.{w}
      ((Functor.whiskeringLeftObjCompIso e.op.functor
        (e.inverse ⋙ (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι).op).symm ≪≫
        (Functor.whiskeringLeft _ _ _).mapIso (NatIso.op hComp.symm))

/-- The underlying presheaf of `restrictedYonedaEquivFlat 𝒜` is naturally isomorphic to the
restricted shrunk Yoneda functor along `FinitelyPresented 𝒜 ⥤ 𝒜`. -/
noncomputable def restrictedYonedaEquivFlatCompToPresheaf [IsFinitelyAccessibleCategory.{w} 𝒜] :
    (restrictedYonedaEquivFlat.{w} 𝒜).functor ⋙
        (ModCat.flat.{w} (FinitelyPresented.{w} 𝒜)).ι ⋙
        ModCat.toPresheaf (FinitelyPresented.{w} 𝒜) ≅
      Presheaf.restrictedShrinkYoneda.{w}
        (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι := by
  letI := smallModelPreadditive.{w} 𝒜
  haveI := smallModelHasFiniteBiproducts.{w} 𝒜
  let e := equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)
  let eSmall := e.symm
  haveI : eSmall.functor.Additive := eSmall.fullyFaithfulFunctor.additive_ofFullyFaithful
  let eFlat := ModCat.flatEquivInd (SmallModel.{w} (FinitelyPresented.{w} 𝒜))
  let hFlat : eFlat.inverse ⋙ (ModCat.flat.{w} _).ι ⋙ ModCat.toPresheaf _ ≅
      Ind.inclusion _ :=
    (Functor.associator _ _ _).symm ≪≫
      Iso.inverseCompIso (G := eFlat) (ModCat.flatEquivIndCompInclusion _).symm
  let hRestr : eSmall.restrictFlat.inverse ⋙
        (ModCat.flat.{w} (FinitelyPresented.{w} 𝒜)).ι ⋙
        ModCat.toPresheaf (FinitelyPresented.{w} 𝒜) ≅
      ((ModCat.flat.{w} _).ι ⋙ ModCat.toPresheaf _) ⋙
        (Functor.whiskeringLeft _ _ _).obj e.op.functor :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eSmall.restrictFlatInverseCompιIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (ModCat.flat.{w} _).ι
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)) ≪≫
      (Functor.associator _ _ _).symm
  unfold restrictedYonedaEquivFlat
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (equivIndFinitelyPresented.{w} 𝒜).functor
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft eFlat.inverse hRestr ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight hFlat _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (equivIndFinitelyPresentedCompInclusion.{w} 𝒜) _ ≪≫
    restrictedShrinkYonedaWhiskeringIso.{w} 𝒜

/-- Crawley-Boevey's representation theorem: every finitely accessible additive category is
equivalent to the category of flat modules over its finitely presentable objects. -/
theorem nonempty_restrictedYonedaEquivFlat [IsFinitelyAccessibleCategory.{w} 𝒜] :
    Nonempty (𝒜 ≌ (ModCat.flat.{w} (FinitelyPresented.{w} 𝒜)).FullSubcategory) :=
  ⟨restrictedYonedaEquivFlat.{w} 𝒜⟩

/-- An additive category is finitely accessible if and only if it is equivalent to the category
of flat modules over a small additive category. -/
theorem isFinitelyAccessibleCategory_iff_nonempty_equiv_flat :
    IsFinitelyAccessibleCategory.{w} 𝒜 ↔
      ∃ (C : Type w) (_ : SmallCategory C) (_ : Preadditive C) (_ : HasFiniteBiproducts C),
        Nonempty (𝒜 ≌ (ModCat.flat.{w} C).FullSubcategory) := by
  constructor
  · intro _
    let _ := smallModelPreadditive.{w} 𝒜
    have := smallModelHasFiniteBiproducts.{w} 𝒜
    exact ⟨SmallModel.{w} (FinitelyPresented.{w} 𝒜), inferInstance, inferInstance, inferInstance,
      ⟨(equivIndFinitelyPresented.{w} 𝒜).trans
        (ModCat.flatEquivInd (SmallModel.{w} (FinitelyPresented.{w} 𝒜))).symm⟩⟩
  · rintro ⟨C, _, _, _, ⟨e⟩⟩
    exact e.symm.isCardinalAccessibleCategory (ℵ₀ : Cardinal.{w})

end Representation

end TauCeti
