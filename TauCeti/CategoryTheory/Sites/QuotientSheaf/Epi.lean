/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Map
import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Epimorphisms of quotient sheaves

For an equivalence relation `(t', s')` on `V`, the morphism `U/R ⟶ V/R'` induced by `a : U ⟶ V` is
an epimorphism exactly when every morphism into `V` is, locally for the topology, related by `R'`
to a morphism that factors through `a`. In other words, the saturation of the image of `a` under
`R'` covers `V`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.epi_map_iff`: the criterion, under the hypothesis that
  `(t', s')` is an equivalence relation.

## References

* [Stacks Project, Lemma 39.20.3](https://stacks.math.columbia.edu/tag/03C5)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [J.Subcanonical]
  [HasWeakSheafify J (Type (max v w))] {R U R' V : C} {s t : R ⟶ U} {s' t' : R' ⟶ V}

/-- For an equivalence relation `(t', s')` on `V`, the morphism `U/R ⟶ V/R'` induced by `a` and
`r` is an epimorphism if and only if for every `v : X ⟶ V` there is a covering sieve of `X` on whose
members `g : Y ⟶ X` there are `x : Y ⟶ U` and `e : Y ⟶ R'` with `e ≫ t' = g ≫ v` and
`e ≫ s' = x ≫ a`. -/
theorem quotientSheaf.epi_map_iff [HasSheafify J (Type (max v w))]
    (h' : IsEquivalenceRelation t' s') (a : U ⟶ V) (r : R ⟶ R') (hs : r ≫ s' = s ≫ a)
    (ht : r ≫ t' = t ≫ a) :
    Epi (quotientSheaf.map.{w} J a r hs ht) ↔
      ∀ ⦃X : C⦄ (v : X ⟶ V), ∃ S ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g →
        ∃ x : Y ⟶ U, ∃ e : Y ⟶ R', e ≫ t' = g ≫ v ∧ e ≫ s' = x ≫ a := by
  have hπ : quotientSheaf.π.{w} J s t ≫ quotientSheaf.map.{w} J a r hs ht =
      J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t' := quotientSheaf.π_map a r hs ht
  -- A point of `U` lifts a section of `V/R'` exactly when it does so through `a`.
  have key {X Y : C} (v : X ⟶ V) (g : Y ⟶ X) (x : Y ⟶ U) :
      (quotientSheaf.π.{w} J s t ≫ quotientSheaf.map.{w} J a r hs ht).hom.app (op Y)
          (J.uliftYonedaEquiv (J.uliftYoneda.{w}.map x)) =
        (quotientSheaf.{w} J s' t').obj.map g.op
          (J.uliftYonedaEquiv (J.uliftYoneda.{w}.map v ≫ quotientSheaf.π.{w} J s' t')) ↔
      J.uliftYoneda.{w}.map (g ≫ v) ≫ quotientSheaf.π.{w} J s' t' =
        J.uliftYoneda.{w}.map (x ≫ a) ≫ quotientSheaf.π.{w} J s' t' := by
    rw [← J.uliftYonedaEquiv_comp, J.uliftYonedaEquiv_naturality,
      J.uliftYonedaEquiv.apply_eq_iff_eq, hπ, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, eq_comm]
  have hsurj : Epi (quotientSheaf.map.{w} J a r hs ht) ↔ Sheaf.IsLocallySurjective
      (quotientSheaf.π.{w} J s t ≫ quotientSheaf.map.{w} J a r hs ht) := by
    rw [Sheaf.isLocallySurjective_iff_epi]
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ epi_of_epi (quotientSheaf.π.{w} J s t) _⟩
  rw [hsurj]
  refine ⟨fun _ X v ↦ ?_, fun hS ↦ ⟨fun {X} β ↦ ?_⟩⟩
  · refine ⟨_, Presheaf.imageSieve_mem J
      (quotientSheaf.π.{w} J s t ≫ quotientSheaf.map.{w} J a r hs ht).hom
      (J.uliftYonedaEquiv (J.uliftYoneda.{w}.map v ≫ quotientSheaf.π.{w} J s' t')),
      fun Y g ⟨z, hz⟩ ↦ ?_⟩
    obtain ⟨x, hx⟩ := J.uliftYoneda.{w}.map_surjective (J.uliftYonedaEquiv.symm z)
    rw [← J.uliftYonedaEquiv.apply_symm_apply z, ← hx, key] at hz
    exact ⟨x, (quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h').1 hz⟩
  -- Lift `β` to `V` locally, and then to `U` locally.
  have : Sheaf.IsLocallySurjective (quotientSheaf.π.{w} J s' t') :=
    quotientSheaf.isLocallySurjective_π
  refine J.transitive (Presheaf.imageSieve_mem J (quotientSheaf.π.{w} J s' t').hom β) _
    fun Y g ⟨z, hz⟩ ↦ ?_
  obtain ⟨v, hv⟩ := J.uliftYoneda.{w}.map_surjective (J.uliftYonedaEquiv.symm z)
  obtain ⟨S, hS, hS'⟩ := hS v
  refine J.superset_covering (fun Z k hk ↦ ?_) hS
  obtain ⟨x, e, hev, hex⟩ := hS' k hk
  refine ⟨J.uliftYonedaEquiv (J.uliftYoneda.{w}.map x), ?_⟩
  rw [op_comp, Functor.map_comp_apply, ← hz, ← J.uliftYonedaEquiv.apply_symm_apply z, ← hv,
    ← J.uliftYonedaEquiv_comp (J.uliftYoneda.{w}.map v), key]
  exact quotientSheaf.uliftYoneda_map_π_eq_of_factor.{w} (J := J) e hev hex

end TauCeti.CategoryTheory
