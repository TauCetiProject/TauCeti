/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.Limits

/-!
# Sections of filtered colimits of sheaves

Let `A` be a concrete category whose forgetful functor preserves colimits of a filtered shape `I`,
for example sets, abelian groups or modules over a ring. A colimit of sheaves with values in `A` is
the sheafification of the colimit of the underlying presheaves
(`CategoryTheory.Sheaf.W_isColimit_desc`). So for a colimit cocone `c` on a diagram `K` of shape `I`
of such sheaves, a section of `c.pt` comes locally from a member of the diagram, and two sections of
a member of the diagram which agree in `c.pt` agree locally at a later stage. The stage depends on
the member of the covering.

## Main results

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
