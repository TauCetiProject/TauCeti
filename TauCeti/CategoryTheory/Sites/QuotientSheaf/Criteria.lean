/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Map
import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# When a map of quotient sheaves is a monomorphism or an epimorphism

Let `(t, s) : R ⇉ U` and `(t', s') : R' ⇉ V` be internal equivalence relations on a subcanonical
site, and let `a : U ⟶ V` and `r : R ⟶ R'` be compatible with them. This file characterises when
the induced map `U/R ⟶ V/R'` of quotient sheaves is a monomorphism or an epimorphism, in terms of
morphisms of the site alone. No limits in the site are assumed.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.mono_map_iff`: the map is a monomorphism exactly when `R`
  is the inverse image of `R'` along `a × a`, on points with values in objects of the site.
* `TauCeti.CategoryTheory.quotientSheaf.epi_map_iff`: the map is an epimorphism exactly when,
  locally on `V`, every point of `V` is `R'`-equivalent to the image of a point of `U`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]
  [HasSheafify J (Type (max v w))] {R U R' V : C} {s t : R ⟶ U} {s' t' : R' ⟶ V}

omit [HasSheafify J (Type (max v w))] in
/-- Two morphisms from a representable sheaf agree if they agree on the identity. -/
private theorem hom_ext_app_id {T : C} {F : Sheaf J (Type (max v w))}
    {φ ψ : J.uliftYoneda.{w}.obj T ⟶ F}
    (h : φ.hom.app (op T) (ULift.up (𝟙 T)) = ψ.hom.app (op T) (ULift.up (𝟙 T))) : φ = ψ :=
  J.uliftYonedaEquiv.injective h

omit [HasSheafify J (Type (max v w))] in
/-- Composing with a map of representable sheaves is evaluation on the composite morphism. -/
private theorem app_uliftYoneda_map_comp {T T' : C} {F : Sheaf J (Type (max v w))}
    (φ : J.uliftYoneda.{w}.obj T' ⟶ F) (x : T ⟶ T') :
    (J.uliftYoneda.{w}.map x ≫ φ).hom.app (op T) (ULift.up (𝟙 T)) =
      φ.hom.app (op T) (ULift.up x) :=
  congrArg (fun y ↦ φ.hom.app (op T) (ULift.up y)) (Category.id_comp x)

omit [HasSheafify J (Type (max v w))] in
/-- The value of a map out of a representable sheaf at `f` is the restriction along `f` of its value
at the identity. -/
private theorem app_eq_map {T V : C} {F : Sheaf J (Type (max v w))}
    (φ : J.uliftYoneda.{w}.obj V ⟶ F) (f : T ⟶ V) :
    φ.hom.app (op T) (ULift.up f) = F.obj.map f.op (φ.hom.app (op V) (ULift.up (𝟙 V))) := by
  have h := NatTrans.naturality_apply φ.hom f.op (ULift.up.{w} (𝟙 V) : ULift.{w} (V ⟶ V))
  exact (congrArg (fun y ↦ φ.hom.app (op T) (ULift.up y)) (Category.comp_id f).symm).trans h

/-- **Monomorphisms of quotient sheaves.** For equivalence relations `(t, s)` on `U` and `(t', s')`
on `V`, the induced map `U/R ⟶ V/R'` is a monomorphism if and only if every pair `(x, y)` of
points of `U` whose images are related by `R'` is already related by `R`. -/
theorem quotientSheaf.mono_map_iff (h : IsEquivalenceRelation t s)
    (h' : IsEquivalenceRelation t' s') (a : U ⟶ V) (r : R ⟶ R') (hs : r ≫ s' = s ≫ a)
    (ht : r ≫ t' = t ≫ a) :
    Mono (quotientSheaf.map.{w} J a r hs ht) ↔
      ∀ ⦃T : C⦄ (x y : T ⟶ U) (e : T ⟶ R'), e ≫ t' = x ≫ a → e ≫ s' = y ≫ a →
        ∃ e₀ : T ⟶ R, e₀ ≫ t = x ∧ e₀ ≫ s = y := by
  have key {T : C} (x : T ⟶ U) :
      (J.uliftYoneda.{w}.map x ≫ quotientSheaf.π.{w} J s t) ≫ quotientSheaf.map.{w} J a r hs ht =
        J.uliftYoneda.{w}.map (x ≫ a) ≫ quotientSheaf.π.{w} J s' t' := by
    rw [Category.assoc, quotientSheaf.π_map, Functor.map_comp, Category.assoc]
  refine ⟨fun hm T x y e hx hy ↦
    (quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h).1 ?_, fun H ↦ ?_⟩
  · rw [← cancel_mono (quotientSheaf.map.{w} J a r hs ht), key, key]
    exact quotientSheaf.uliftYoneda_map_π_eq_of_factor e hx hy
  refine (sheafToPresheaf J _).mono_of_mono_map ?_
  refine (NatTrans.mono_iff_mono_app _).2 fun ⟨T⟩ ↦ (mono_iff_injective _).2 fun z z' hz ↦ ?_
  have hπ : Sheaf.IsLocallySurjective (quotientSheaf.π.{w} J s t) :=
    quotientSheaf.isLocallySurjective_π
  refine (((isSheaf_iff_isSheaf_of_type J _).1 (quotientSheaf.{w} J s t).property _
    (J.intersection_covering (hπ.imageSieve_mem z) (hπ.imageSieve_mem z'))).isSeparatedFor).ext
    fun T' f ⟨⟨⟨x⟩, hx⟩, ⟨⟨y⟩, hy⟩⟩ ↦ ?_
  rw [← hx, ← hy]
  have hxy : J.uliftYoneda.{w}.map (x ≫ a) ≫ quotientSheaf.π.{w} J s' t' =
      J.uliftYoneda.{w}.map (y ≫ a) ≫ quotientSheaf.π.{w} J s' t' := by
    refine hom_ext_app_id J ?_
    rw [← key, ← key]
    -- `key` composes maps of sheaves; here we read both sides as sections over `T'`.
    change (quotientSheaf.map.{w} J a r hs ht).hom.app (op T')
        ((J.uliftYoneda.{w}.map x ≫ quotientSheaf.π.{w} J s t).hom.app (op T') ⟨𝟙 T'⟩) =
      (quotientSheaf.map.{w} J a r hs ht).hom.app (op T')
        ((J.uliftYoneda.{w}.map y ≫ quotientSheaf.π.{w} J s t).hom.app (op T') ⟨𝟙 T'⟩)
    rw [app_uliftYoneda_map_comp, app_uliftYoneda_map_comp, hx, hy]
    have nat := NatTrans.naturality_apply (quotientSheaf.map.{w} J a r hs ht).hom f.op
    exact (nat z).trans ((congrArg (fun y ↦ (quotientSheaf.{w} J s' t').obj.map f.op y) hz).trans
      (nat z').symm)
  obtain ⟨e, hex, hey⟩ := (quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h').1 hxy
  obtain ⟨e₀, rfl, rfl⟩ := H x y e hex hey
  have := congrArg (fun φ : J.uliftYoneda.{w}.obj T' ⟶ quotientSheaf.{w} J s t ↦
    φ.hom.app (op T') (ULift.up (𝟙 T')))
    (quotientSheaf.uliftYoneda_map_π_eq_of_factor.{w} (J := J) (s' := s) (t' := t) e₀ rfl rfl)
  simpa only [app_uliftYoneda_map_comp, ULift.up_down] using this

/-- **Epimorphisms of quotient sheaves.** For an equivalence relation `(t', s')` on `V`, the induced
map `U/R ⟶ V/R'` is an epimorphism if and only if there is a covering sieve of `V` whose arrows
are all `R'`-equivalent to images of points of `U`. -/
theorem quotientSheaf.epi_map_iff (h' : IsEquivalenceRelation t' s') (a : U ⟶ V) (r : R ⟶ R')
    (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a) :
    Epi (quotientSheaf.map.{w} J a r hs ht) ↔
      ∃ S ∈ J V, ∀ ⦃T : C⦄ (f : T ⟶ V), S f →
        ∃ (x : T ⟶ U) (e : T ⟶ R'), e ≫ t' = f ∧ e ≫ s' = x ≫ a := by
  have key : quotientSheaf.π.{w} J s t ≫ quotientSheaf.map.{w} J a r hs ht =
      J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t' := quotientSheaf.π_map _ _ _ _
  refine ⟨fun hm ↦ ?_, fun ⟨S, hS, H⟩ ↦ ⟨fun {F} g g' hg ↦ quotientSheaf.hom_ext ?_⟩⟩
  · have : Epi (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') := by
      rw [← key]; exact epi_comp _ _
    have hsurj : Sheaf.IsLocallySurjective
        (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') :=
      (Sheaf.isLocallySurjective_iff_epi _).2 this
    refine ⟨_, hsurj.imageSieve_mem
      ((quotientSheaf.π.{w} J s' t').hom.app (op V) ⟨𝟙 V⟩), fun T f ⟨x, hx⟩ ↦ ?_⟩
    refine ⟨x.down,
      (quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h').1 (hom_ext_app_id J ?_)⟩
    rw [Functor.map_comp, Category.assoc, app_uliftYoneda_map_comp, app_uliftYoneda_map_comp,
      ULift.up_down]
    exact (app_eq_map J _ f).trans hx.symm
  · refine hom_ext_app_id J ?_
    refine (((isSheaf_iff_isSheaf_of_type J _).1 F.property S hS).isSeparatedFor).ext
      fun T f hf ↦ ?_
    obtain ⟨x, e, he, he'⟩ := H f hf
    have hf' : J.uliftYoneda.{w}.map f ≫ quotientSheaf.π.{w} J s' t' =
        J.uliftYoneda.{w}.map x ≫ quotientSheaf.π.{w} J s t ≫
          quotientSheaf.map.{w} J a r hs ht := by
      rw [key, ← Functor.map_comp_assoc]
      exact quotientSheaf.uliftYoneda_map_π_eq_of_factor e he he'
    have res (φ : quotientSheaf.{w} J s' t' ⟶ F) :
        F.obj.map f.op ((quotientSheaf.π.{w} J s' t' ≫ φ).hom.app (op V) (ULift.up (𝟙 V))) =
          (J.uliftYoneda.{w}.map f ≫ quotientSheaf.π.{w} J s' t' ≫ φ).hom.app (op T)
            (ULift.up (𝟙 T)) := by
      rw [app_uliftYoneda_map_comp]
      exact (app_eq_map J _ f).symm
    rw [res, res, reassoc_of% hf', reassoc_of% hf', hg]

end TauCeti.CategoryTheory
