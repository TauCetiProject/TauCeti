/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.Exact.Product
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor

/-!
# The Q-construction of a product of exact categories

In the product of two exact categories `E` and `E'`, with the componentwise exact structure
`E.prod E'`, a morphism is an inflation or a deflation exactly when both of its components are. So a
span of the product with deflation and inflation legs is a pair of such spans, one of `E` and one of
`E'`, and two spans of the product are isomorphic exactly when both components are. This file shows
that Quillen's Q-construction of the product is accordingly the product of the two Q-constructions:
the functor `Q(E.prod E') ⥤ Q(E) × Q(E')` induced by the two projections is an isomorphism of
categories.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.prodFunctor`: the functor `Q(E.prod E') ⥤ Q(E) × Q(E')`
  induced by the two projections.
* `TauCeti.ExactStructure.QConstruction.prodInverse`: the functor `Q(E) × Q(E') ⥤ Q(E.prod E')` in
  the other direction, which sends a pair of objects to the object of the pair.
* `TauCeti.ExactStructure.QConstruction.prodIsoCat`: the isomorphism of categories
  `Q(E.prod E') ≅ Q(E) × Q(E')` formed by these two functors.

## Main results

* `TauCeti.ExactStructure.QConstruction.prodFunctor_map_homMk`: the functor sends the Q-morphism of
  a span to the pair of Q-morphisms of its two components.
* `TauCeti.ExactStructure.QConstruction.prodInverse_map_homMk`: the inverse sends the Q-morphisms of
  two spans to the Q-morphism of the span of pairs.
* `TauCeti.ExactStructure.QConstruction.map_prod_comp_prodFunctor`: the identification commutes
  with the functors induced by a product of two conflation-exact functors.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, formula (8).
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Elementary properties 6.4, pp. IV.55--IV.56.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Limits
open scoped _root_.CategoryTheory.Prod

universe v v' u u'

namespace ExactStructure.QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  (E : ExactStructure C) (E' : ExactStructure D)

/-- The functor `Q(E.prod E') ⥤ Q(E) × Q(E')` induced by the two projections of the product. -/
-- Exposed, like `TauCeti.ExactStructure.QConstruction.opFunctor`, so that
-- `(prodFunctor E E').obj (mk (E.prod E') X)` reduces to `(mk E X.1, mk E' X.2)`: the statement of
-- `prodFunctor_map_homMk` needs this to elaborate.
@[expose] noncomputable def prodFunctor :
    (E.prod E').QConstruction ⥤ E.QConstruction × E'.QConstruction :=
  (map (isConflationExact_fst_prod E E')).prod' (map (isConflationExact_snd_prod E E'))

/-- The two components of `prodFunctor E E'` are the functors induced by the two projections. -/
theorem prodFunctor_def : prodFunctor E E' =
    (map (isConflationExact_fst_prod E E')).prod' (map (isConflationExact_snd_prod E E')) :=
  rfl

/-- The functor `prodFunctor E E'` sends the object of a pair to the pair of objects. -/
@[simp]
theorem prodFunctor_obj_mk (X : C × D) :
    (prodFunctor E E').obj (mk (E.prod E') X) = (mk E X.1, mk E' X.2) :=
  rfl

/-- The functor `prodFunctor E E'` sends the Q-morphism of a span to the pair of the Q-morphisms of
its two components. -/
@[simp]
theorem prodFunctor_map_homMk {X Y M : C × D} {p : M ⟶ X} (hp : (E.prod E').IsDeflation p)
    {i : M ⟶ Y} (hi : (E.prod E').IsInflation i) :
    (prodFunctor E E').map (homMk p hp i hi) =
      homMk p.1 ((prod_isDeflation_iff E E' p).1 hp).1 i.1 ((prod_isInflation_iff E E' i).1 hi).1 ×ₘ
        homMk p.2 ((prod_isDeflation_iff E E' p).1 hp).2 i.2
          ((prod_isInflation_iff E E' i).1 hi).2 :=
  Prod.ext (map_map_homMk (isConflationExact_fst_prod E E') p hp i hi)
    (map_map_homMk (isConflationExact_snd_prod E E') p hp i hi)

/-- The functor `prodFunctor E E'` sends the Q-morphism of an inflation to the pair of those of its
two components. -/
@[simp]
theorem prodFunctor_map_ofInflation {X Y : C × D} (i : X ⟶ Y) (hi : (E.prod E').IsInflation i) :
    (prodFunctor E E').map (ofInflation i hi) =
      ofInflation i.1 ((prod_isInflation_iff E E' i).1 hi).1 ×ₘ
        ofInflation i.2 ((prod_isInflation_iff E E' i).1 hi).2 :=
  Prod.ext (map_map_ofInflation (isConflationExact_fst_prod E E') i hi)
    (map_map_ofInflation (isConflationExact_snd_prod E E') i hi)

/-- The functor `prodFunctor E E'` sends the reversed Q-morphism of a deflation to the pair of those
of its two components. -/
@[simp]
theorem prodFunctor_map_ofDeflation {X Y : C × D} (p : X ⟶ Y) (hp : (E.prod E').IsDeflation p) :
    (prodFunctor E E').map (ofDeflation p hp) =
      ofDeflation p.1 ((prod_isDeflation_iff E E' p).1 hp).1 ×ₘ
        ofDeflation p.2 ((prod_isDeflation_iff E E' p).1 hp).2 :=
  Prod.ext (map_map_ofDeflation (isConflationExact_fst_prod E E') p hp)
    (map_map_ofDeflation (isConflationExact_snd_prod E E') p hp)

/-- **The Q-construction of a product.** The functor `Q(E.prod E') ⥤ Q(E) × Q(E')` induced by the
two projections is an isomorphism of categories. -/
instance isIso_prodFunctor : (prodFunctor E E').IsIso where
  faithful := ⟨fun {X Y} f g h ↦ by
    obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective (X := X.obj) (Y := Y.obj) f
    obtain ⟨N, q, hq, j, hj, rfl⟩ := homMk_surjective (X := X.obj) (Y := Y.obj) g
    have h' := ((prodFunctor_map_homMk E E' hp hi).symm.trans h).trans
      (prodFunctor_map_homMk E E' hq hj)
    obtain ⟨e₁, hp₁, hi₁⟩ := homMk_eq_homMk_iff.1 (congrArg Prod.fst h')
    obtain ⟨e₂, hp₂, hi₂⟩ := homMk_eq_homMk_iff.1 (congrArg Prod.snd h')
    exact homMk_eq_homMk_iff.2 ⟨e₁.prod e₂, Prod.hom_ext hp₁ hp₂, Prod.hom_ext hi₁ hi₂⟩⟩
  full := ⟨fun {X Y} f ↦ by
    obtain ⟨M₁, p₁, hp₁, i₁, hi₁, h₁⟩ := homMk_surjective (X := X.obj.1) (Y := Y.obj.1) f.1
    obtain ⟨M₂, p₂, hp₂, i₂, hi₂, h₂⟩ := homMk_surjective (X := X.obj.2) (Y := Y.obj.2) f.2
    exact ⟨homMk (M := (M₁, M₂)) (X := X.obj) (Y := Y.obj) (p₁, p₂)
      ((prod_isDeflation_iff E E' _).2 ⟨hp₁, hp₂⟩) (i₁, i₂)
      ((prod_isInflation_iff E E' _).2 ⟨hi₁, hi₂⟩),
      (prodFunctor_map_homMk E E' _ _).trans (Prod.ext h₁ h₂)⟩⟩
  bijective_obj := Function.bijective_iff_has_inverse.2
    ⟨fun Z ↦ mk (E.prod E') (Z.1.obj, Z.2.obj), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The functor `Q(E) × Q(E') ⥤ Q(E.prod E')` inverse to `prodFunctor E E'`, which sends
`(mk E X, mk E' Y)` to `mk (E.prod E') (X, Y)`. -/
-- Exposed for the same reason as `prodFunctor`. The two functors are inverse to each other on
-- objects by definition, so the preimage of a morphism needs no transport.
@[expose] noncomputable def prodInverse :
    E.QConstruction × E'.QConstruction ⥤ (E.prod E').QConstruction where
  obj Z := mk (E.prod E') (Z.1.obj, Z.2.obj)
  map f := (prodFunctor E E').preimage f
  map_id _ := (prodFunctor E E').preimage_id
  map_comp {X Y Z} f g := (prodFunctor E E').preimage_comp (X := mk (E.prod E') (X.1.obj, X.2.obj))
    (Y := mk (E.prod E') (Y.1.obj, Y.2.obj)) (Z := mk (E.prod E') (Z.1.obj, Z.2.obj)) f g

/-- The functor `prodInverse E E'` sends a pair of objects to the object of the pair. -/
@[simp]
theorem prodInverse_obj_mk (X : C) (Y : D) :
    (prodInverse E E').obj (mk E X, mk E' Y) = mk (E.prod E') (X, Y) :=
  rfl

/-- The functor `prodInverse E E'` sends the pair of the Q-morphisms of two spans to the Q-morphism
of the span of pairs. -/
@[simp]
theorem prodInverse_map_homMk {X Y M : C} {X' Y' M' : D} {p : M ⟶ X} (hp : E.IsDeflation p)
    {i : M ⟶ Y} (hi : E.IsInflation i) {p' : M' ⟶ X'} (hp' : E'.IsDeflation p') {i' : M' ⟶ Y'}
    (hi' : E'.IsInflation i') :
    (prodInverse E E').map (homMk p hp i hi ×ₘ homMk p' hp' i' hi') =
      homMk (X := (X, X')) (Y := (Y, Y')) (M := (M, M')) (p, p')
        ((prod_isDeflation_iff E E' _).2 ⟨hp, hp'⟩) (i, i')
        ((prod_isInflation_iff E E' _).2 ⟨hi, hi'⟩) :=
  (prodFunctor E E').map_injective
    (((prodFunctor E E').map_preimage _).trans
      (prodFunctor_map_homMk E E' (X := (X, X')) (Y := (Y, Y')) (M := (M, M'))
        (p := (p, p')) (i := (i, i'))
        ((prod_isDeflation_iff E E' _).2 ⟨hp, hp'⟩)
        ((prod_isInflation_iff E E' _).2 ⟨hi, hi'⟩)).symm)

/-- The functor `prodInverse E E'` sends the pair of the Q-morphisms of two inflations to the
Q-morphism of their pair. -/
@[simp]
theorem prodInverse_map_ofInflation {X Y : C} {X' Y' : D} {i : X ⟶ Y} (hi : E.IsInflation i)
    {i' : X' ⟶ Y'} (hi' : E'.IsInflation i') :
    (prodInverse E E').map (ofInflation i hi ×ₘ ofInflation i' hi') =
      ofInflation (X := (X, X')) (Y := (Y, Y')) (i, i')
        ((prod_isInflation_iff E E' _).2 ⟨hi, hi'⟩) :=
  (prodFunctor E E').map_injective (((prodFunctor E E').map_preimage _).trans
    (prodFunctor_map_ofInflation E E' (X := (X, X')) (Y := (Y, Y')) (i, i')
      ((prod_isInflation_iff E E' _).2 ⟨hi, hi'⟩)).symm)

/-- The functor `prodInverse E E'` sends the pair of the reversed Q-morphisms of two deflations to
the reversed Q-morphism of their pair. -/
@[simp]
theorem prodInverse_map_ofDeflation {X Y : C} {X' Y' : D} {p : X ⟶ Y} (hp : E.IsDeflation p)
    {p' : X' ⟶ Y'} (hp' : E'.IsDeflation p') :
    (prodInverse E E').map (ofDeflation p hp ×ₘ ofDeflation p' hp') =
      ofDeflation (X := (X, X')) (Y := (Y, Y')) (p, p')
        ((prod_isDeflation_iff E E' _).2 ⟨hp, hp'⟩) :=
  (prodFunctor E E').map_injective (((prodFunctor E E').map_preimage _).trans
    (prodFunctor_map_ofDeflation E E' (X := (X, X')) (Y := (Y, Y')) (p, p')
      ((prod_isDeflation_iff E E' _).2 ⟨hp, hp'⟩)).symm)

/-- The isomorphism of categories `Q(E.prod E') ≅ Q(E) × Q(E')` given by the two projections. -/
noncomputable def prodIsoCat :
    IsoCat (E.prod E').QConstruction (E.QConstruction × E'.QConstruction) where
  functor := prodFunctor E E'
  inverse := prodInverse E E'
  -- The composites are the identity on objects by definition, and on morphisms because
  -- `prodInverse` takes preimages under `prodFunctor`.
  unit_eq := Functor.hext (fun _ ↦ rfl) fun _ _ f ↦
    heq_of_eq ((prodFunctor E E').preimage_map f).symm
  counit_eq := Functor.hext (fun _ ↦ rfl) fun Z W f ↦
    heq_of_eq ((prodFunctor E E').map_preimage (X := mk (E.prod E') (Z.1.obj, Z.2.obj))
      (Y := mk (E.prod E') (W.1.obj, W.2.obj)) f)

/-- The functor underlying `prodIsoCat E E'` is `prodFunctor E E'`. -/
@[simp]
theorem prodIsoCat_functor : (prodIsoCat E E').functor = prodFunctor E E' :=
  (rfl)

/-- The inverse of `prodIsoCat E E'` is `prodInverse E E'`. -/
@[simp]
theorem prodIsoCat_inverse : (prodIsoCat E E').inverse = prodInverse E E' :=
  (rfl)

section Map

variable {E E'} {C₁ : Type*} [Category* C₁] [Preadditive C₁] [HasZeroObject C₁]
  [HasBinaryBiproducts C₁] {D₁ : Type*} [Category* D₁] [Preadditive D₁] [HasZeroObject D₁]
  [HasBinaryBiproducts D₁] {E₁ : ExactStructure C₁} {E₁' : ExactStructure D₁}
  {F : C ⥤ C₁} {G : D ⥤ D₁} [F.Additive] [G.Additive]

/-- The identification of the Q-construction of a product with the product of the Q-constructions
commutes with the functors induced by a product of two conflation-exact functors. -/
theorem map_prod_comp_prodFunctor (hF : E.IsConflationExact E₁ F)
    (hG : E'.IsConflationExact E₁' G) :
    map (hF.prod hG) ⋙ prodFunctor E₁ E₁' = prodFunctor E E' ⋙ (map hF).prod (map hG) :=
  -- Both sides are pairs of functors by definition, so it is enough to compare their components,
  -- which are the functors induced by the two composites of exact functors in a commuting square.
  congrArg₂ Functor.prod'
    ((map_comp (hF.prod hG) (isConflationExact_fst_prod E₁ E₁')).symm.trans
      (map_comp (isConflationExact_fst_prod E E') hF))
    ((map_comp (hF.prod hG) (isConflationExact_snd_prod E₁ E₁')).symm.trans
      (map_comp (isConflationExact_snd_prod E E') hG))

end Map

end ExactStructure.QConstruction

end TauCeti
