/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Map
import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Monomorphisms of quotient sheaves

For equivalence relations `(t, s)` on `U` and `(t', s')` on `V`, the morphism `U/R ⟶ V/R'` induced
by `a : U ⟶ V` is a monomorphism exactly when `R` is the inverse image of `R'` under `a × a`: two
morphisms into `U` are related by `R` as soon as their composites with `a` are related by `R'`.
This identifies the quotient of an inverse image relation with a subsheaf of the quotient.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.mono_map_iff`: the criterion, under the hypotheses that
  both pre-relations are equivalence relations.

## References

* [Stacks Project, Lemma 39.20.4](https://stacks.math.columbia.edu/tag/045Y)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [J.Subcanonical]
  [HasWeakSheafify J (Type (max v w))] {R U R' V : C} {s t : R ⟶ U} {s' t' : R' ⟶ V}

/-- For equivalence relations `(t, s)` on `U` and `(t', s')` on `V`, the morphism `U/R ⟶ V/R'`
induced by `a` and `r` is a monomorphism if and only if every pair `x y : T ⟶ U` for which
`(x ≫ a, y ≫ a)` factors through `(t', s')` factors through `(t, s)`. -/
theorem quotientSheaf.mono_map_iff [HasSheafify J (Type (max v w))]
    (h : IsEquivalenceRelation t s) (h' : IsEquivalenceRelation t' s') (a : U ⟶ V) (r : R ⟶ R')
    (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a) :
    Mono (quotientSheaf.map.{w} J a r hs ht) ↔
      ∀ ⦃T : C⦄ (x y : T ⟶ U), (∃ e : T ⟶ R', e ≫ t' = x ≫ a ∧ e ≫ s' = y ≫ a) →
        ∃ e : T ⟶ R, e ≫ t = x ∧ e ≫ s = y := by
  -- The composites with the projection of `U/R` can be computed on `V`.
  have hπ {T : C} (x : T ⟶ U) :
      (J.uliftYoneda.{w}.map x ≫ quotientSheaf.π.{w} J s t) ≫ quotientSheaf.map.{w} J a r hs ht =
        J.uliftYoneda.{w}.map (x ≫ a) ≫ quotientSheaf.π.{w} J s' t' := by
    rw [Category.assoc, quotientSheaf.π_map, Functor.map_comp, Category.assoc]
  refine ⟨fun _ T x y ⟨e, hex, hey⟩ ↦ (quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h).1 ?_,
    fun hR ↦ ?_⟩
  · rw [← cancel_mono (quotientSheaf.map.{w} J a r hs ht), hπ, hπ]
    exact quotientSheaf.uliftYoneda_map_π_eq_of_factor.{w} (J := J) e hex hey
  have : Sheaf.IsLocallySurjective (quotientSheaf.π.{w} J s t) :=
    quotientSheaf.isLocallySurjective_π
  suffices ∀ X, Function.Injective ((quotientSheaf.map.{w} J a r hs ht).hom.app X) by
    have : ∀ X, Mono ((quotientSheaf.map.{w} J a r hs ht).hom.app X) :=
      fun X ↦ (mono_iff_injective _).2 (this X)
    have := NatTrans.mono_of_mono_app (quotientSheaf.map.{w} J a r hs ht).hom
    exact Sheaf.Hom.mono_of_presheaf_mono _ _ _
  intro X α β hαβ
  -- Lift both sections to `U` on a common covering sieve.
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 (quotientSheaf.{w} J s t).property _
    (J.intersection_covering
      (Presheaf.imageSieve_mem J (quotientSheaf.π.{w} J s t).hom α)
      (Presheaf.imageSieve_mem J (quotientSheaf.π.{w} J s t).hom β))).isSeparatedFor).ext
    fun Y g hg ↦ ?_
  have lift (γ : (quotientSheaf.{w} J s t).obj.obj X)
      (hγ : Presheaf.imageSieve (quotientSheaf.π.{w} J s t).hom γ g) :
      ∃ x : Y ⟶ U, (quotientSheaf.{w} J s t).obj.map g.op γ =
        J.uliftYonedaEquiv (J.uliftYoneda.{w}.map x ≫ quotientSheaf.π.{w} J s t) := by
    obtain ⟨z, hz⟩ := hγ
    obtain ⟨x, hx⟩ := J.uliftYoneda.{w}.map_surjective (J.uliftYonedaEquiv.symm z)
    exact ⟨x, by rw [J.uliftYonedaEquiv_comp, hx, Equiv.apply_symm_apply, hz]⟩
  obtain ⟨x, hx⟩ := lift α hg.1
  obtain ⟨y, hy⟩ := lift β hg.2
  have hxy : J.uliftYoneda.{w}.map (x ≫ a) ≫ quotientSheaf.π.{w} J s' t' =
      J.uliftYoneda.{w}.map (y ≫ a) ≫ quotientSheaf.π.{w} J s' t' := by
    refine (hπ x).symm.trans (Eq.trans (J.uliftYonedaEquiv.injective ?_) (hπ y))
    rw [J.uliftYonedaEquiv_comp, J.uliftYonedaEquiv_comp _ (quotientSheaf.map.{w} J a r hs ht),
      ← hx, ← hy, NatTrans.naturality_apply, NatTrans.naturality_apply, hαβ]
  obtain ⟨e, hex, hey⟩ := hR x y ((quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h').1 hxy)
  rw [hx, hy, quotientSheaf.uliftYoneda_map_π_eq_of_factor.{w} (J := J) e hex hey]

end TauCeti.CategoryTheory
