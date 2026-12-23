/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Sections of filtered colimits of abelian sheaves

A colimit of abelian sheaves is the sheafification of the colimit of the underlying presheaves. So
for a colimit cocone `c` on a filtered diagram `K` of abelian sheaves, a section of `c.pt` comes
locally from a member of the diagram, and a section of a member of the diagram which vanishes in
`c.pt` vanishes locally at a later stage. The stage depends on the member of the covering.

## Main results

* `CategoryTheory.Sheaf.exists_sieve_exists_ι_app_eq`: sections of the colimit locally lift.
* `CategoryTheory.Sheaf.exists_sieve_exists_map_app_eq_zero`: sections which vanish in the colimit
  vanish locally at a later stage.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type v} [SmallCategory I]
  {K : I ⥤ Sheaf J AddCommGrpCat.{v}}

/-- Moving a section along the diagram does not change its image in the cocone point. -/
lemma ι_app_map_app (c : Cocone K) {i j : I} (φ : i ⟶ j) {W : Cᵒᵖ} (s : (K.obj i).obj.obj W) :
    (c.ι.app j).hom.app W ((K.map φ).hom.app W s) = (c.ι.app i).hom.app W s := by
  rw [← c.w φ, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]

variable [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  {c : Cocone K}

/-- The colimit of the underlying presheaves maps to a colimit of abelian sheaves by a locally
bijective morphism. -/
private lemma exists_isLocallyBijective (hc : IsColimit c) :
    ∃ q : (colimit.cocone (K ⋙ sheafToPresheaf J AddCommGrpCat.{v})).pt ⟶ c.pt.obj,
      (∀ (i : I) {W : Cᵒᵖ} (t : (K.obj i).obj.obj W),
        q.app W (((colimit.cocone (K ⋙ sheafToPresheaf J AddCommGrpCat.{v})).ι.app i).app W t) =
          (c.ι.app i).hom.app W t) ∧
      Presheaf.IsLocallyInjective J q ∧ Presheaf.IsLocallySurjective J q := by
  let E := colimit.cocone (K ⋙ sheafToPresheaf J AddCommGrpCat.{v})
  have hE := colimit.isColimit (K ⋙ sheafToPresheaf J AddCommGrpCat.{v})
  let e : (Sheaf.sheafifyCocone E).pt ≅ c.pt :=
    (Sheaf.isColimitSheafifyCocone E hE).coconePointUniqueUpToIso hc
  let u : sheafify J E.pt ⟶ c.pt.obj := e.hom.hom
  have : IsIso u := inferInstanceAs (IsIso ((sheafToPresheaf J _).map e.hom))
  let q : E.pt ⟶ c.pt.obj := toSheafify J E.pt ≫ u
  have hq (i : I) : E.ι.app i ≫ q = (c.ι.app i).hom := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ u) (Sheaf.sheafifyCocone_ι_app_val E i).symm).trans ?_
    exact congrArg (fun f ↦ f.hom) (IsColimit.comp_coconePointUniqueUpToIso_hom
      (Sheaf.isColimitSheafifyCocone E hE) hc i)
  exact ⟨q, fun i W t ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hq i) W) t,
    (J.W_iff_isLocallyBijective q).1
      (J.W.comp_mem _ _ (J.W_toSheafify E.pt) (MorphismProperty.of_isIso J.W u))⟩

variable [IsFiltered I]

/-- Locally, a section of a filtered colimit of abelian sheaves comes from a member of the
diagram. -/
lemma exists_sieve_exists_ι_app_eq (hc : IsColimit c) {U : C} (s : c.pt.obj.obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃W : C⦄ (f : W ⟶ U), S f → ∃ (i : I) (t : (K.obj i).obj.obj (op W)),
      (c.ι.app i).hom.app (op W) t = c.pt.obj.map f.op s := by
  obtain ⟨q, hq, -, _⟩ := exists_isLocallyBijective hc
  refine ⟨_, Presheaf.imageSieve_mem J q s, fun W f ⟨r, hr⟩ ↦ ?_⟩
  -- Sections of the presheaf colimit are elements of the colimit of the groups of sections.
  obtain ⟨i, t, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget AddCommGrpCat.{v})
      (isColimitOfPreserves ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op W))
        (colimit.isColimit (K ⋙ sheafToPresheaf J AddCommGrpCat.{v})))) r
  exact ⟨i, t, (hq i t).symm.trans hr⟩

/-- A section of a member of a filtered diagram of abelian sheaves which vanishes in the colimit
vanishes locally at a later stage of the diagram. -/
lemma exists_sieve_exists_map_app_eq_zero (hc : IsColimit c) {U : C} (i : I)
    (t : (K.obj i).obj.obj (op U)) (ht : (c.ι.app i).hom.app (op U) t = 0) :
    ∃ S ∈ J U, ∀ ⦃W : C⦄ (f : W ⟶ U), S f →
      ∃ (j : I) (φ : i ⟶ j), (K.map φ).hom.app (op W) ((K.obj i).obj.map f.op t) = 0 := by
  obtain ⟨q, hq, _, -⟩ := exists_isLocallyBijective hc
  let E := colimit.cocone (K ⋙ sheafToPresheaf J AddCommGrpCat.{v})
  refine ⟨_, Presheaf.equalizerSieve_mem J q ((E.ι.app i).app (op U) t) 0 (by
    rw [hq, ht, map_zero]), fun W f hf ↦ ?_⟩
  have h₀ : (E.ι.app i).app (op W) ((K.obj i).obj.map f.op t) = (E.ι.app i).app (op W) 0 := by
    rw [map_zero]
    refine (ConcreteCategory.congr_hom ((E.ι.app i).naturality f.op) t).trans ?_
    exact Eq.trans hf (map_zero ((E.pt.map f.op).hom))
  obtain ⟨j, φ, hφ⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (forget AddCommGrpCat.{v})
      (isColimitOfPreserves ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op W))
        (colimit.isColimit (K ⋙ sheafToPresheaf J AddCommGrpCat.{v}))))
    ((K.obj i).obj.map f.op t) (0 : (K.obj i).obj.obj (op W))).1 h₀
  exact ⟨j, φ, hφ.trans (map_zero ((K.map φ).hom.app (op W)).hom)⟩

end CategoryTheory.Sheaf
