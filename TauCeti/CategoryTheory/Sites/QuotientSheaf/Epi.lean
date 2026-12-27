/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Map
import Mathlib.CategoryTheory.Sites.Subcanonical

/-!
# Epimorphisms of quotient sheaves

Let `J` be a subcanonical Grothendieck topology on a category `C`, let `s t : R ⟶ U` be a
pre-relation on `U`, let `(t', s')` be an equivalence relation on `V` with `s' t' : R' ⟶ V`, and let
`a : U ⟶ V` and `r : R ⟶ R'` be compatible with them (`r ≫ s' = s ≫ a` and `r ≫ t' = t ≫ a`).
This file characterises when the induced morphism `U/R ⟶ V/R'` of quotient sheaves
(`TauCeti.CategoryTheory.quotientSheaf.map`) is an epimorphism. This holds exactly when every
morphism into `V` is, locally for `J`, related by `R'` to a morphism that factors through `a`.
If the fibre product `U ×_V R'` of `a` and `s'` exists, the condition says that its map to `V`
induced by `t'` is a covering.

The criterion reduces the surjectivity of a morphism between two quotients, where `a` itself need
not be a covering, to a covering in the site. The relation `R` plays no role in it: it is a
statement on the composite `h_U ⟶ h_V ⟶ V/R'`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.epi_uliftYoneda_map_π_iff`: the criterion for
  `h_U ⟶ h_V ⟶ V/R'`.
* `TauCeti.CategoryTheory.quotientSheaf.epi_map_iff_epi_uliftYoneda_map_π`: the morphism
  `U/R ⟶ V/R'` is an epimorphism if and only if `h_U ⟶ h_V ⟶ V/R'` is one.
* `TauCeti.CategoryTheory.quotientSheaf.epi_map_iff`: the criterion for `U/R ⟶ V/R'`.
* `TauCeti.CategoryTheory.quotientSheaf.epi_uliftYoneda_map_π_of_factor` and
  `TauCeti.CategoryTheory.quotientSheaf.epi_map_of_factor`: the sufficient directions, for an
  arbitrary pre-relation `(t', s')`.
* `TauCeti.CategoryTheory.quotientSheaf.epi_uliftYoneda_map_π_iff_mem` and
  `TauCeti.CategoryTheory.quotientSheaf.epi_map_iff_mem`: the criterion in terms of the covering
  `U ×_V R' ⟶ V`; `TauCeti.CategoryTheory.quotientSheaf.epi_uliftYoneda_map_π_of_mem` and
  `TauCeti.CategoryTheory.quotientSheaf.epi_map_of_mem` are the sufficient directions, for an
  arbitrary pre-relation `(t', s')`.

## References

* [Stacks Project, Lemma 39.20.5](https://stacks.math.columbia.edu/tag/045Z): for a restricted
  relation, its covering hypothesis on `U' ×_U R ⟶ U` is the condition here, and the criterion
  generalises the surjectivity in its conclusion. The converse implication is not stated there.
* [Stacks Project, Lemma 39.20.4](https://stacks.math.columbia.edu/tag/045Y): when two sections
  agree in the quotient.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [J.Subcanonical]
  [HasSheafify J (Type (max v w))] {R U R' V : C} {s t : R ⟶ U} {s' t' : R' ⟶ V}

/-- Let `(t', s')` be a pre-relation on `V` and `a : U ⟶ V`. If for every `v : X ⟶ V` there is a
covering sieve of `X` on whose members `g : Y ⟶ X` there are `x : Y ⟶ U` and `e : Y ⟶ R'` with
`e ≫ t' = g ≫ v` and `e ≫ s' = x ≫ a`, then `h_U ⟶ h_V ⟶ V/R'` is an epimorphism. -/
theorem quotientSheaf.epi_uliftYoneda_map_π_of_factor (a : U ⟶ V)
    (hV : ∀ ⦃X : C⦄ (v : X ⟶ V), ∃ S ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g →
      ∃ x : Y ⟶ U, ∃ e : Y ⟶ R', e ≫ t' = g ≫ v ∧ e ≫ s' = x ≫ a) :
    Epi (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') := by
  rw [← Sheaf.isLocallySurjective_iff_epi]
  have hπ : Sheaf.IsLocallySurjective (quotientSheaf.π.{w} J s' t') :=
    quotientSheaf.isLocallySurjective_π
  -- Lift a section `β` of `V/R'` to `V` locally, and then to `U` locally.
  refine ⟨fun β ↦ J.transitive (hπ.imageSieve_mem β) _ fun Y g ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := J.uliftYoneda.{w}.map_surjective (J.uliftYonedaEquiv.symm z)
  have hβ : (quotientSheaf.{w} J s' t').obj.map g.op β =
      J.uliftYonedaEquiv (J.uliftYoneda.{w}.map v ≫ quotientSheaf.π.{w} J s' t') := by
    rw [J.uliftYonedaEquiv_comp, hv, Equiv.apply_symm_apply, hz]
  obtain ⟨S, hS, hS'⟩ := hV v
  refine J.superset_covering (fun Z k hk ↦ ?_) hS
  obtain ⟨x, e, hev, hex⟩ := hS' k hk
  refine ⟨J.uliftYonedaEquiv (J.uliftYoneda.{w}.map x), ?_⟩
  rw [op_comp, Functor.map_comp_apply, hβ, J.uliftYonedaEquiv_naturality,
    ← J.uliftYonedaEquiv_comp]
  simpa only [Functor.map_comp, Category.assoc] using congrArg J.uliftYonedaEquiv
    (quotientSheaf.uliftYoneda_map_π_eq_of_factor.{w} (J := J) e hev hex).symm

/-- For an equivalence relation `(t', s')` on `V` and `a : U ⟶ V`, the composite `h_U ⟶ h_V ⟶ V/R'`
is an epimorphism if and only if for every `v : X ⟶ V` there is a covering sieve of `X` on whose
members `g : Y ⟶ X` there are `x : Y ⟶ U` and `e : Y ⟶ R'` with `e ≫ t' = g ≫ v` and
`e ≫ s' = x ≫ a`. -/
theorem quotientSheaf.epi_uliftYoneda_map_π_iff (h' : IsEquivalenceRelation t' s') (a : U ⟶ V) :
    Epi (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') ↔
      ∀ ⦃X : C⦄ (v : X ⟶ V), ∃ S ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g →
        ∃ x : Y ⟶ U, ∃ e : Y ⟶ R', e ≫ t' = g ≫ v ∧ e ≫ s' = x ≫ a := by
  refine ⟨fun hepi X v ↦ ?_, quotientSheaf.epi_uliftYoneda_map_π_of_factor a⟩
  have hsurj := (Sheaf.isLocallySurjective_iff_epi _).2 hepi
  -- The class of `v` lifts to `U` on a covering sieve of `X`.
  refine ⟨_, hsurj.imageSieve_mem
    (J.uliftYonedaEquiv (J.uliftYoneda.{w}.map v ≫ quotientSheaf.π.{w} J s' t')),
    fun Y g ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := J.uliftYoneda.{w}.map_surjective (J.uliftYonedaEquiv.symm z)
  refine ⟨x, (quotientSheaf.uliftYoneda_map_π_eq_iff.{w} (J := J) h').1 ?_⟩
  rw [← J.uliftYonedaEquiv.apply_symm_apply z, ← hx, ← J.uliftYonedaEquiv_comp,
    J.uliftYonedaEquiv_naturality] at hz
  simpa only [Functor.map_comp, Category.assoc] using (J.uliftYonedaEquiv.injective hz).symm

/-- The morphism `U/R ⟶ V/R'` induced by `a` and `r` is an epimorphism if and only if the composite
`h_U ⟶ h_V ⟶ V/R'` is one. -/
theorem quotientSheaf.epi_map_iff_epi_uliftYoneda_map_π (a : U ⟶ V) (r : R ⟶ R')
    (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a) :
    Epi (quotientSheaf.map.{w} J a r hs ht) ↔
      Epi (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') := by
  rw [← quotientSheaf.π_map a r hs ht, epi_comp_iff_of_epi]

/-- Let `(t', s')` be a pre-relation on `V`. If for every `v : X ⟶ V` there is a covering sieve of
`X` on whose members `g : Y ⟶ X` there are `x : Y ⟶ U` and `e : Y ⟶ R'` with `e ≫ t' = g ≫ v` and
`e ≫ s' = x ≫ a`, then the morphism `U/R ⟶ V/R'` induced by `a` and `r` is an epimorphism. -/
theorem quotientSheaf.epi_map_of_factor (a : U ⟶ V) (r : R ⟶ R') (hs : r ≫ s' = s ≫ a)
    (ht : r ≫ t' = t ≫ a)
    (hV : ∀ ⦃X : C⦄ (v : X ⟶ V), ∃ S ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g →
      ∃ x : Y ⟶ U, ∃ e : Y ⟶ R', e ≫ t' = g ≫ v ∧ e ≫ s' = x ≫ a) :
    Epi (quotientSheaf.map.{w} J a r hs ht) :=
  (quotientSheaf.epi_map_iff_epi_uliftYoneda_map_π a r hs ht).2
    (quotientSheaf.epi_uliftYoneda_map_π_of_factor a hV)

/-- For an equivalence relation `(t', s')` on `V`, the morphism `U/R ⟶ V/R'` induced by `a` and
`r` is an epimorphism if and only if for every `v : X ⟶ V` there is a covering sieve of `X` on whose
members `g : Y ⟶ X` there are `x : Y ⟶ U` and `e : Y ⟶ R'` with `e ≫ t' = g ≫ v` and
`e ≫ s' = x ≫ a`. -/
theorem quotientSheaf.epi_map_iff (h' : IsEquivalenceRelation t' s') (a : U ⟶ V) (r : R ⟶ R')
    (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a) :
    Epi (quotientSheaf.map.{w} J a r hs ht) ↔
      ∀ ⦃X : C⦄ (v : X ⟶ V), ∃ S ∈ J X, ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g →
        ∃ x : Y ⟶ U, ∃ e : Y ⟶ R', e ≫ t' = g ≫ v ∧ e ≫ s' = x ≫ a :=
  (quotientSheaf.epi_map_iff_epi_uliftYoneda_map_π a r hs ht).trans
    (quotientSheaf.epi_uliftYoneda_map_π_iff h' a)

section Pullback

variable (a : U ⟶ V) [HasPullback a s']

/-- Let `(t', s')` be a pre-relation on `V`. If the map `U ×_V R' ⟶ V` induced by `t'` is a
covering, where the fibre product is that of `a` and `s'`, then `h_U ⟶ h_V ⟶ V/R'` is an
epimorphism. -/
theorem quotientSheaf.epi_uliftYoneda_map_π_of_mem
    (hV : Sieve.generate (Presieve.singleton (pullback.snd a s' ≫ t')) ∈ J V) :
    Epi (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') := by
  refine quotientSheaf.epi_uliftYoneda_map_π_of_factor a fun X v ↦
    ⟨_, J.pullback_stable v hV, fun Y g ⟨Z, k, _, hf, hk⟩ ↦ ?_⟩
  obtain ⟨⟩ := hf
  exact ⟨k ≫ pullback.fst a s', k ≫ pullback.snd a s', by simpa using hk,
    by simp [pullback.condition]⟩

/-- For an equivalence relation `(t', s')` on `V`, the composite `h_U ⟶ h_V ⟶ V/R'` is an
epimorphism if and only if the map `U ×_V R' ⟶ V` induced by `t'` is a covering, where the fibre
product is that of `a` and `s'`. -/
theorem quotientSheaf.epi_uliftYoneda_map_π_iff_mem (h' : IsEquivalenceRelation t' s') :
    Epi (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') ↔
      Sieve.generate (Presieve.singleton (pullback.snd a s' ≫ t')) ∈ J V := by
  refine ⟨fun hepi ↦ ?_, quotientSheaf.epi_uliftYoneda_map_π_of_mem a⟩
  -- Apply the criterion to the identity of `V`.
  obtain ⟨S, hS, hS'⟩ := (quotientSheaf.epi_uliftYoneda_map_π_iff h' a).1 hepi (𝟙 V)
  refine J.superset_covering (fun Y g hg ↦ ?_) hS
  obtain ⟨x, e, hev, hex⟩ := hS' g hg
  exact ⟨_, pullback.lift x e hex.symm, _, Presieve.singleton_self _, by simpa using hev⟩

variable (r : R ⟶ R') (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a)

/-- Let `(t', s')` be a pre-relation on `V`. If the map `U ×_V R' ⟶ V` induced by `t'` is a
covering, where the fibre product is that of `a` and `s'`, then the morphism `U/R ⟶ V/R'` induced
by `a` and `r` is an epimorphism. -/
theorem quotientSheaf.epi_map_of_mem
    (hV : Sieve.generate (Presieve.singleton (pullback.snd a s' ≫ t')) ∈ J V) :
    Epi (quotientSheaf.map.{w} J a r hs ht) :=
  (quotientSheaf.epi_map_iff_epi_uliftYoneda_map_π a r hs ht).2
    (quotientSheaf.epi_uliftYoneda_map_π_of_mem a hV)

/-- For an equivalence relation `(t', s')` on `V`, the morphism `U/R ⟶ V/R'` induced by `a` and `r`
is an epimorphism if and only if the map `U ×_V R' ⟶ V` induced by `t'` is a covering, where the
fibre product is that of `a` and `s'`. -/
theorem quotientSheaf.epi_map_iff_mem (h' : IsEquivalenceRelation t' s') :
    Epi (quotientSheaf.map.{w} J a r hs ht) ↔
      Sieve.generate (Presieve.singleton (pullback.snd a s' ≫ t')) ∈ J V :=
  (quotientSheaf.epi_map_iff_epi_uliftYoneda_map_π a r hs ht).trans
    (quotientSheaf.epi_uliftYoneda_map_π_iff_mem a h')

end Pullback

end TauCeti.CategoryTheory
