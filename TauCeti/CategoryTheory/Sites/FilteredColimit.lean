/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Sections of filtered colimits of sheaves

Let `A` be a concrete category whose forgetful functor preserves colimits of a filtered shape `I`,
for example sets, abelian groups or modules over a ring. A colimit of sheaves with values in `A` is
the sheafification of the colimit of the underlying presheaves. So for a colimit cocone `c` on a
diagram `K` of shape `I` of such sheaves, a section of `c.pt` comes locally from a member of the
diagram, and two sections of a member of the diagram which agree in `c.pt` agree locally at a later
stage. The stage depends on the member of the covering.

## Main results

* `CategoryTheory.Sheaf.comp_hom_app_apply`: composites of morphisms of sheaves, on sections.
* `CategoryTheory.Sheaf.W_isColimit_desc`: for a diagram of sheaves of any shape, with values in any
  category, the map from the colimit of the underlying presheaves to the colimit of the sheaves
  becomes an isomorphism after sheafification. For concrete categories it is locally injective and
  locally surjective (`CategoryTheory.Sheaf.isLocallyInjective_isColimit_desc`,
  `CategoryTheory.Sheaf.isLocallySurjective_isColimit_desc`).
* `CategoryTheory.Sheaf.exists_sieve_exists_ι_app_eq`: sections of the colimit locally lift.
* `CategoryTheory.Sheaf.exists_sieve_exists_map_app_eq`: sections which agree in the colimit agree
  locally at a later stage.
-/

public section

universe w v' u' v u v₁ u₁

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type v₁} [Category.{u₁} I]
  {A : Type u'} [Category.{v'} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] {K : I ⥤ Sheaf J A}

/-- A composite of morphisms of sheaves acts on sections by applying the two morphisms in turn. -/
lemma comp_hom_app_apply {F G H : Sheaf J A} (f : F ⟶ G) (g : G ⟶ H) {W : Cᵒᵖ}
    (s : ToType (F.obj.obj W)) : (f ≫ g).hom.app W s = g.hom.app W (f.hom.app W s) := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]

/-- Moving a section along the diagram does not change its image in the cocone point. -/
lemma ι_app_map_app (c : Cocone K) {i j : I} (φ : i ⟶ j) {W : Cᵒᵖ}
    (s : ToType ((K.obj i).obj.obj W)) :
    (c.ι.app j).hom.app W ((K.map φ).hom.app W s) = (c.ι.app i).hom.app W s := by
  rw [← c.w φ, comp_hom_app_apply]

section Comparison

variable [HasWeakSheafify J A] {c : Cocone K} {E : Cocone (K ⋙ sheafToPresheaf J A)}

omit [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] in
/-- The comparison map from the colimit of the presheaves underlying a diagram of sheaves to the
colimit of the diagram becomes an isomorphism after sheafification. The diagram can have any
shape. -/
lemma W_isColimit_desc (hE : IsColimit E) (hc : IsColimit c) :
    J.W (hE.desc ((sheafToPresheaf J A).mapCocone c)) := by
  have hE' := Sheaf.isColimitSheafifyCocone E hE
  let e : (Sheaf.sheafifyCocone E).pt ≅ c.pt := hE'.coconePointUniqueUpToIso hc
  let u : sheafify J E.pt ≅ c.pt.obj := (sheafToPresheaf J A).mapIso e
  have h : hE.desc ((sheafToPresheaf J A).mapCocone c) = toSheafify J E.pt ≫ u.hom := by
    refine (hE.uniq ((sheafToPresheaf J A).mapCocone c) _ fun i ↦ ?_).symm
    -- `sheafify J E.pt` is the presheaf underlying `(Sheaf.sheafifyCocone E).pt` only by unfolding,
    -- so the two composites are compared as terms, not by rewriting.
    have h : (E.ι.app i ≫ toSheafify J E.pt) ≫ u.hom = (c.ι.app i).hom :=
      (congrArg (· ≫ u.hom) (Sheaf.sheafifyCocone_ι_app_val E i).symm).trans
        (congrArg (·.hom) (hE'.comp_coconePointUniqueUpToIso_hom hc i))
    rwa [Category.assoc] at h
  rw [h]
  exact J.W.comp_mem _ _ (J.W_toSheafify E.pt) (MorphismProperty.of_isIso J.W u.hom)

variable [J.WEqualsLocallyBijective A]

/-- The comparison map from the colimit of the presheaves underlying a diagram of sheaves to the
colimit of the diagram is locally injective. -/
lemma isLocallyInjective_isColimit_desc (hE : IsColimit E) (hc : IsColimit c) :
    Presheaf.IsLocallyInjective J (hE.desc ((sheafToPresheaf J A).mapCocone c)) :=
  ((J.W_iff_isLocallyBijective _).1 (W_isColimit_desc hE hc)).1

/-- The comparison map from the colimit of the presheaves underlying a diagram of sheaves to the
colimit of the diagram is locally surjective. -/
lemma isLocallySurjective_isColimit_desc (hE : IsColimit E) (hc : IsColimit c) :
    Presheaf.IsLocallySurjective J (hE.desc ((sheafToPresheaf J A).mapCocone c)) :=
  ((J.W_iff_isLocallyBijective _).1 (W_isColimit_desc hE hc)).2

end Comparison

variable [HasWeakSheafify J A] [J.WEqualsLocallyBijective A] [HasColimitsOfShape I A] {c : Cocone K}
  [PreservesColimitsOfShape I (forget A)]

/-- The sections over `W` of the colimit of the underlying presheaves are the colimit of the sets of
sections over `W`. -/
private noncomputable def isColimitSections (K : I ⥤ Sheaf J A) (W : Cᵒᵖ) :
    IsColimit (((evaluation Cᵒᵖ A).obj W ⋙ forget A).mapCocone
      (colimit.cocone (K ⋙ sheafToPresheaf J A))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

/-- Locally, a section of a colimit of sheaves, of a shape whose colimits the forgetful functor
preserves, comes from a member of the diagram. -/
lemma exists_sieve_exists_ι_app_eq (hc : IsColimit c) {U : C} (s : ToType (c.pt.obj.obj (op U))) :
    ∃ S ∈ J U, ∀ ⦃W : C⦄ (f : W ⟶ U), S f → ∃ (i : I) (t : ToType ((K.obj i).obj.obj (op W))),
      (c.ι.app i).hom.app (op W) t = c.pt.obj.map f.op s := by
  let hE := colimit.isColimit (K ⋙ sheafToPresheaf J A)
  let q := hE.desc ((sheafToPresheaf J A).mapCocone c)
  have hq (i : I) : colimit.ι (K ⋙ sheafToPresheaf J A) i ≫ q = (c.ι.app i).hom := hE.fac _ i
  have : Presheaf.IsLocallySurjective J q := isLocallySurjective_isColimit_desc hE hc
  refine ⟨_, Presheaf.imageSieve_mem J q s, fun W f ⟨r, hr⟩ ↦ ?_⟩
  obtain ⟨i, t, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitSections K (op W)) r
  refine ⟨i, t, ?_⟩
  rw [← hq, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact hr

/-- Two sections of a member of a filtered diagram of sheaves which agree in the colimit agree
locally at a later stage of the diagram. -/
lemma exists_sieve_exists_map_app_eq [IsFiltered I] (hc : IsColimit c) {U : C} (i : I)
    (t t' : ToType ((K.obj i).obj.obj (op U)))
    (ht : (c.ι.app i).hom.app (op U) t = (c.ι.app i).hom.app (op U) t') :
    ∃ S ∈ J U, ∀ ⦃W : C⦄ (f : W ⟶ U), S f → ∃ (j : I) (φ : i ⟶ j),
      (K.map φ).hom.app (op W) ((K.obj i).obj.map f.op t) =
        (K.map φ).hom.app (op W) ((K.obj i).obj.map f.op t') := by
  let hE := colimit.isColimit (K ⋙ sheafToPresheaf J A)
  let q := hE.desc ((sheafToPresheaf J A).mapCocone c)
  have hq (i : I) : colimit.ι (K ⋙ sheafToPresheaf J A) i ≫ q = (c.ι.app i).hom := hE.fac _ i
  have : Presheaf.IsLocallyInjective J q := isLocallyInjective_isColimit_desc hE hc
  let a := colimit.ι (K ⋙ sheafToPresheaf J A) i
  refine ⟨_, Presheaf.equalizerSieve_mem J q (a.app (op U) t) (a.app (op U) t') (by
    simpa only [← hq, NatTrans.comp_app, ConcreteCategory.comp_apply] using ht), fun W f hf ↦ ?_⟩
  refine (Types.FilteredColimit.isColimit_eq_iff' (isColimitSections K (op W)) _ _).1 ?_
  exact (a.naturality_apply f.op t).trans (Eq.trans hf (a.naturality_apply f.op t').symm)

end CategoryTheory.Sheaf
