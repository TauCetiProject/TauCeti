/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.SimplicialSet
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Detecting categorical equivalences by function complexes

The Yoneda argument uses the connected components of the cores of functor
quasicategories. Currying lets us use the same test for all parameter spaces.
See Kerodon, Proposition 4.5.4.8 and Cisinski, *Higher Categories and Homotopical
Algebra*, Theorem 3.6.8.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X Y C : SSet.{u}}

lemma bijective_mapπ₀_core_map_of_isEquivalence [Quasicategory X] [Quasicategory Y]
    (p : X ⟶ Y) [(mapHomotopyCategory p).IsEquivalence] :
    Function.Bijective (mapπ₀ (core.map p)) := by
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := coreComponent_surjective _ a
    obtain ⟨y, rfl⟩ := coreComponent_surjective _ b
    rw [mapπ₀_core_map_coreComponent, mapπ₀_core_map_coreComponent,
      coreComponent_eq_iff_nonempty_iso] at h
    exact (coreComponent_eq_iff_nonempty_iso x y).mpr
      ⟨(mapHomotopyCategory p).preimageIso h.some⟩
  · intro c
    obtain ⟨y, rfl⟩ := coreComponent_surjective _ c
    obtain ⟨x, e, he⟩ := (essSurj_mapHomotopyCategory_iff p).mp inferInstance y
    exact ⟨coreComponent x, by rw [mapπ₀_core_map_coreComponent, coreComponent_eq_iff]
                               exact ⟨e, he⟩⟩

private lemma bijective_postcomp [Quasicategory C] {f : X ⟶ Y}
    (hf : categoricalEquivalences f) (K : SSet.{u}) :
    Function.Bijective (mapπ₀ (core.map ((ihom K).map ((pre f).app C)))) := by
  have hn : (pre (f ▷ K)).app C ≫ (ihomCurryIso X K C).hom =
      (ihomCurryIso Y K C).hom ≫ (ihom K).map ((pre f).app C) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_natural_right,
      uncurry_pre_app, ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
      associator_inv_naturality_left_assoc]
  have h := (categoricalEquivalences.whiskerRight hf K) C
  have hb (A : SSet.{u}) := bijective_core_map_of_isIso (ihomCurryIso A K C).hom
  have he := (hb X).comp h
  rwa [← mapπ₀_core_map_comp, hn, mapπ₀_core_map_comp,
    Function.Bijective.of_comp_iff _ (hb Y)] at he

private lemma postcomp_vertex {K : SSet.{u}} (p : X ⟶ Y) (g : K ⟶ X) :
    mapπ₀ (core.map ((ihom K).map p)) (coreComponent ((ihomObj₀Equiv K X).symm g)) =
      coreComponent ((ihomObj₀Equiv K Y).symm (g ≫ p)) := by
  rw [mapπ₀_core_map_coreComponent]
  apply congrArg coreComponent
  apply (ihomObj₀Equiv K Y).injective
  rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A functor of quasicategories inducing bijections on isomorphism classes of
diagrams of every shape is an equivalence. -/
theorem QCat.isCategoricalEquivalence_of_postcomp {A B : QCat.{u}} (p : A ⟶ B)
    (hp : ∀ K : SSet.{u}, Function.Bijective (mapπ₀ (core.map ((ihom K).map p.hom)))) :
    QCat.IsCategoricalEquivalence p := by
  obtain ⟨c, hc⟩ := (hp B.obj).surjective
    (coreComponent ((ihomObj₀Equiv B.obj B.obj).symm (𝟙 B.obj)))
  obtain ⟨v, rfl⟩ := coreComponent_surjective _ c
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv B.obj A.obj).symm.surjective v
  rw [postcomp_vertex] at hc
  have h : coreComponent ((ihomObj₀Equiv A.obj A.obj).symm (p.hom ≫ g)) =
      coreComponent ((ihomObj₀Equiv A.obj A.obj).symm (𝟙 A.obj)) := by
    apply (hp A.obj).injective
    have hpre := congrArg (mapπ₀ (core.map ((pre p.hom).app B.obj))) hc
    rw [mapπ₀_core_map_coreComponent, mapπ₀_core_map_coreComponent,
      pre_app_app_ihomObj₀Equiv_symm, pre_app_app_ihomObj₀Equiv_symm, Category.comp_id] at hpre
    rw [postcomp_vertex, postcomp_vertex, Category.assoc, Category.id_comp]
    exact hpre
  obtain ⟨α, hα⟩ := (coreComponent_eq_iff _ _).mp h
  obtain ⟨β, hβ⟩ := (coreComponent_eq_iff _ _).mp hc
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk g) hα hβ

/-- Function complexes detect categorical equivalences by equivalences of quasicategories. -/
theorem categoricalEquivalences_iff_pre_app (f : X ⟶ Y) :
    categoricalEquivalences f ↔ ∀ (C : SSet.{u}) [Quasicategory C],
      QCat.IsCategoricalEquivalence (X := ⟨(ihom Y).obj C, inferInstance⟩)
        (Y := ⟨(ihom X).obj C, inferInstance⟩) (ObjectProperty.homMk ((pre f).app C)) := by
  refine ⟨fun hf C _ ↦ QCat.isCategoricalEquivalence_of_postcomp _
    (bijective_postcomp hf), fun h C _ ↦ ?_⟩
  have : (mapHomotopyCategory ((pre f).app C)).IsEquivalence :=
    (h C).isEquivalence_mapHomotopyCategory
  exact bijective_mapπ₀_core_map_of_isEquivalence _

/-- It suffices to test the homotopy categories of all function complexes. -/
theorem categoricalEquivalences_iff_mapHomotopyCategory_pre_app (f : X ⟶ Y) :
    categoricalEquivalences f ↔ ∀ (C : SSet.{u}) [Quasicategory C],
      (mapHomotopyCategory ((pre f).app C)).IsEquivalence :=
  ⟨fun hf C _ ↦ ((categoricalEquivalences_iff_pre_app f).mp hf C).isEquivalence_mapHomotopyCategory,
    fun h C _ ↦ have := h C
                bijective_mapπ₀_core_map_of_isEquivalence _⟩

/-- A natural equivalence restricts to a simplicial homotopy on the cores. -/
theorem JHomotopic.nonempty_homotopy_core_map {f g : X ⟶ Y}
    (h : JHomotopic f g) : Nonempty (Homotopy (core.map f) (core.map g)) := by
  obtain ⟨a, ha, hb⟩ := h
  let b := a ≫ (pre X.core.ι).app Y
  have hr : Subcomplex.range (uncurry b) ≤ Y.core := by
    refine (range_le_core_iff _).mpr fun e ↦ ?_
    have he := (Edge.isEquivalence_tensor_iff (Edge.mk' e)).mpr
      ⟨core.isEquivalence _, Edge.isEquivalence_of_kanComplex _⟩
    exact he.mk'_app _
  let k := Subcomplex.lift (uncurry b) hr
  have hk : k ≫ Y.core.ι = uncurry b := Subcomplex.lift_ι _ _
  refine ⟨Homotopy.mk' ((X.core : SSet) ◁ coherentIso.edgeInclusion ≫ k) ?_ ?_⟩
  · rw [← cancel_mono Y.core.ι, Category.assoc, Category.assoc, hk, core.map_ι,
      ← uncurry_natural_left, ι₀, ← ihomObj₀Equiv_app]
    rw [NatTrans.comp_app, types_comp_apply,
      ← yonedaEquiv.symm_apply_apply coherentIso.edgeInclusion,
      coherentIso.yonedaEquiv_edgeInclusion]
    rw [coherentIso.hom.yonedaEquiv_symm_edge_app_zero]
    simp [b, ha, pre_app_app_ihomObj₀Equiv_symm]
  · rw [← cancel_mono Y.core.ι, Category.assoc, Category.assoc, hk, core.map_ι,
      ← uncurry_natural_left, ι₁, ← ihomObj₀Equiv_app]
    rw [NatTrans.comp_app, types_comp_apply,
      ← yonedaEquiv.symm_apply_apply coherentIso.edgeInclusion,
      coherentIso.yonedaEquiv_edgeInclusion]
    rw [coherentIso.hom.yonedaEquiv_symm_edge_app_one]
    simp [b, hb, pre_app_app_ihomObj₀Equiv_symm]

lemma QCat.jHomotopic_of_iso {A B : QCat.{u}} {f g : A ⟶ B} (i : f ≅ g) :
    JHomotopic f.hom g.hom := by
  obtain ⟨e, he, _⟩ := QCat.exists_isEquivalence_of_iso i
  exact (jHomotopic_iff _ _).mpr ((coreComponent_eq_iff _ _).mpr ⟨e, he⟩)

/-- An equivalence of quasicategories restricts to a homotopy equivalence of cores. -/
theorem QCat.IsCategoricalEquivalence.exists_homotopy_inverse_core_map {A B : QCat.{u}}
    {f : A ⟶ B} (hf : QCat.IsCategoricalEquivalence f) :
    ∃ g : (B.obj.core : SSet) ⟶ A.obj.core,
      Nonempty (Homotopy (core.map f.hom ≫ g) (𝟙 _)) ∧
      Nonempty (Homotopy (g ≫ core.map f.hom) (𝟙 _)) := by
  obtain ⟨e, rfl⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence f).mp hf
  refine ⟨core.map e.inv.hom, ?_, ?_⟩
  · rw [← core.map_comp, ← core.map_id]
    exact (QCat.jHomotopic_of_iso e.unit.symm).nonempty_homotopy_core_map
  · rw [← core.map_comp, ← core.map_id]
    exact (QCat.jHomotopic_of_iso e.counit).nonempty_homotopy_core_map

/-- It suffices to test homotopy equivalences on the cores of all function complexes. -/
theorem categoricalEquivalences_iff_core_pre_app (f : X ⟶ Y) :
    categoricalEquivalences f ↔ ∀ (C : SSet.{u}) [Quasicategory C],
      ∃ g : (((ihom X).obj C).core : SSet) ⟶ ((ihom Y).obj C).core,
        Nonempty (Homotopy (core.map ((pre f).app C) ≫ g) (𝟙 _)) ∧
        Nonempty (Homotopy (g ≫ core.map ((pre f).app C)) (𝟙 _)) :=
  ⟨fun hf C _ ↦ ((categoricalEquivalences_iff_pre_app f).mp hf C).exists_homotopy_inverse_core_map,
    fun h C _ ↦ bijective_mapπ₀_of_exists_homotopy_inverse (h C)⟩

/-- On quasicategories the test against arbitrary quasicategories agrees with
equivalence in the bicategory of quasicategories. -/
theorem categoricalEquivalences_iff_of_quasicategory {A B : QCat.{u}} (p : A ⟶ B) :
    categoricalEquivalences p.hom ↔ QCat.IsCategoricalEquivalence p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ (categoricalEquivalences_iff_pre_app _).mpr
    (fun C _ ↦ hp.pre_app C)⟩
  obtain ⟨c, hc⟩ := (hp A.obj).surjective
    (coreComponent ((ihomObj₀Equiv A.obj A.obj).symm (𝟙 A.obj)))
  obtain ⟨v, rfl⟩ := coreComponent_surjective _ c
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv B.obj A.obj).symm.surjective v
  rw [mapπ₀_core_map_coreComponent, pre_app_app_ihomObj₀Equiv_symm] at hc
  have h : coreComponent ((ihomObj₀Equiv B.obj B.obj).symm (g ≫ p.hom)) =
      coreComponent ((ihomObj₀Equiv B.obj B.obj).symm (𝟙 B.obj)) := by
    apply (hp B.obj).injective
    have hpost := congrArg (mapπ₀ (core.map ((ihom A.obj).map p.hom))) hc
    rw [postcomp_vertex, postcomp_vertex, Category.id_comp] at hpost
    rw [mapπ₀_core_map_coreComponent, mapπ₀_core_map_coreComponent,
      pre_app_app_ihomObj₀Equiv_symm, pre_app_app_ihomObj₀Equiv_symm,
      ← Category.assoc, Category.comp_id]
    exact hpost
  obtain ⟨α, hα⟩ := (coreComponent_eq_iff _ _).mp hc
  obtain ⟨β, hβ⟩ := (coreComponent_eq_iff _ _).mp h
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk g) hα hβ

end SSet
