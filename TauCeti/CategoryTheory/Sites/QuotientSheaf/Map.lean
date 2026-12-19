/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.Sites.QuotientSheaf

/-!
# Maps of quotient sheaves

Let `J` be a subcanonical Grothendieck topology on a category `C`. Let `s t : R ⟶ U` and
`s' t' : R' ⟶ V` be two pre-relations. A morphism `a : U ⟶ V` that is carried to `s'` and `t'` by
a morphism `r : R ⟶ R'` (that is, `r ≫ s' = s ≫ a` and `r ≫ t' = t ≫ a`) induces a morphism of
quotient sheaves `U/R ⟶ V/R'`. This file constructs it, shows that it is compatible with identities
and composition, and shows that two such induced morphisms are equal exactly when the pair of
their underlying morphisms factors through `(t', s') : R' ⟶ V × V`, if `(t', s')` is an
equivalence relation.

## Main definitions

* `TauCeti.CategoryTheory.quotientSheaf.map`: the morphism `U/R ⟶ V/R'` induced by `a` and `r`.

## Main results

* `TauCeti.CategoryTheory.quotientSheaf.π_map`: `map` is compatible with the projections.
* `TauCeti.CategoryTheory.quotientSheaf.map_id`,
  `TauCeti.CategoryTheory.quotientSheaf.map_comp`: functoriality of `map`.
* `TauCeti.CategoryTheory.quotientSheaf.map_eq_map_iff`: for an equivalence relation `(t', s')`,
  two induced morphisms are equal if and only if there is `e : U ⟶ R'` with `e ≫ t' = a₁` and
  `e ≫ s' = a₂`.
* `TauCeti.CategoryTheory.quotientSheaf.map_eq_map_of_factor`: the "if" part, without
  hypothesis on `(t', s')`.

## References

* [Stacks Project, Lemma 39.20.4](https://stacks.math.columbia.edu/tag/045Y)
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]
  [HasWeakSheafify J (Type (max v w))] {R U R' V : C} {s t : R ⟶ U} {s' t' : R' ⟶ V}

/-- A morphism `a : U ⟶ V` and a morphism `r : R ⟶ R'` with `r ≫ s' = s ≫ a` and
`r ≫ t' = t ≫ a` induce a morphism of quotient sheaves `U/R ⟶ V/R'`. -/
noncomputable def quotientSheaf.map (a : U ⟶ V) (r : R ⟶ R') (hs : r ≫ s' = s ≫ a)
    (ht : r ≫ t' = t ≫ a) : quotientSheaf.{w} J s t ⟶ quotientSheaf.{w} J s' t' :=
  quotientSheaf.desc (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') (by
    simp only [← Category.assoc, ← Functor.map_comp, ← ht, ← hs]
    simp only [Functor.map_comp, Category.assoc, quotientSheaf.condition])

variable {J}

/-- The induced morphism `U/R ⟶ V/R'` is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.π_map (a : U ⟶ V) (r : R ⟶ R') (hs : r ≫ s' = s ≫ a)
    (ht : r ≫ t' = t ≫ a) :
    quotientSheaf.π.{w} J s t ≫ quotientSheaf.map.{w} J a r hs ht =
      J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t' :=
  quotientSheaf.π_desc _ _

/-- The identity of `U` induces the identity of the quotient sheaf. -/
@[simp]
theorem quotientSheaf.map_id :
    quotientSheaf.map.{w} J (𝟙 U) (𝟙 R) ((Category.id_comp s).trans (Category.comp_id s).symm)
      ((Category.id_comp t).trans (Category.comp_id t).symm) = 𝟙 (quotientSheaf.{w} J s t) :=
  quotientSheaf.hom_ext (by simp)

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
@[reassoc]
theorem quotientSheaf.map_comp {R'' W : C} {s'' t'' : R'' ⟶ W} (a : U ⟶ V) (a' : V ⟶ W)
    (r : R ⟶ R') (r' : R' ⟶ R'') (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a)
    (hs' : r' ≫ s'' = s' ≫ a') (ht' : r' ≫ t'' = t' ≫ a') :
    quotientSheaf.map.{w} J (a ≫ a') (r ≫ r')
        (by rw [Category.assoc, hs', ← Category.assoc, hs, Category.assoc])
        (by rw [Category.assoc, ht', ← Category.assoc, ht, Category.assoc]) =
      quotientSheaf.map.{w} J a r hs ht ≫ quotientSheaf.map.{w} J a' r' hs' ht' :=
  quotientSheaf.hom_ext (by simp)

/-- Two induced morphisms `U/R ⟶ V/R'` agree if the pair `(a₁, a₂)` factors through `(t', s')`,
that is, if some `e : U ⟶ R'` has `e ≫ t' = a₁` and `e ≫ s' = a₂`. -/
theorem quotientSheaf.map_eq_map_of_factor {a₁ a₂ : U ⟶ V} {r₁ r₂ : R ⟶ R'}
    (hs₁ : r₁ ≫ s' = s ≫ a₁) (ht₁ : r₁ ≫ t' = t ≫ a₁)
    (hs₂ : r₂ ≫ s' = s ≫ a₂) (ht₂ : r₂ ≫ t' = t ≫ a₂)
    (e : U ⟶ R') (he₁ : e ≫ t' = a₁) (he₂ : e ≫ s' = a₂) :
    quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁ = quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂ := by
  refine quotientSheaf.hom_ext ?_
  rw [quotientSheaf.π_map, quotientSheaf.π_map, ← he₁, ← he₂, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, quotientSheaf.condition]

/-- For an equivalence relation `(t', s')` on `V`, two induced morphisms `U/R ⟶ V/R'` are equal
if and only if the pair `(a₁, a₂)` factors through `(t', s')`: some `e : U ⟶ R'` has
`e ≫ t' = a₁` and `e ≫ s' = a₂`. -/
theorem quotientSheaf.map_eq_map_iff [HasSheafify J (Type (max v w))]
    (h : IsEquivalenceRelation t' s') {a₁ a₂ : U ⟶ V} {r₁ r₂ : R ⟶ R'}
    (hs₁ : r₁ ≫ s' = s ≫ a₁) (ht₁ : r₁ ≫ t' = t ≫ a₁)
    (hs₂ : r₂ ≫ s' = s ≫ a₂) (ht₂ : r₂ ≫ t' = t ≫ a₂) :
    quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁ = quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂ ↔
      ∃ e : U ⟶ R', e ≫ t' = a₁ ∧ e ≫ s' = a₂ := by
  refine ⟨fun hmap ↦ ?_, fun ⟨e, he₁, he₂⟩ ↦
    quotientSheaf.map_eq_map_of_factor hs₁ ht₁ hs₂ ht₂ e he₁ he₂⟩
  -- Both composites `h_U ⟶ h_V ⟶ V/R'` agree, because `π` is an epimorphism.
  have hq : J.uliftYoneda.{w}.map a₁ ≫ quotientSheaf.π.{w} J s' t' =
      J.uliftYoneda.{w}.map a₂ ≫ quotientSheaf.π.{w} J s' t' :=
    (quotientSheaf.π_map a₁ r₁ hs₁ ht₁).symm.trans
      ((congrArg (quotientSheaf.π.{w} J s t ≫ ·) hmap).trans (quotientSheaf.π_map a₂ r₂ hs₂ ht₂))
  have k := quotientSheaf.kernelPair.{w} (J := J) h
  refine ⟨J.uliftYoneda.{w}.preimage (k.lift _ _ hq), ?_, ?_⟩ <;>
    apply J.uliftYoneda.{w}.map_injective <;> rw [Functor.map_comp, Functor.map_preimage]
  · exact k.lift_fst _ _ _
  · exact k.lift_snd _ _ _

end TauCeti.CategoryTheory
