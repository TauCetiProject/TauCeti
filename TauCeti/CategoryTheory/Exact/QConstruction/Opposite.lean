/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor

/-!
# The Q-construction of the opposite exact category

The inflations of the opposite exact structure `E.op` are the opposites of the deflations of `E`,
and its deflations are the opposites of the inflations of `E`. Consequently a span
`X ↞ M ↣ Y` of `E.op` is a cospan `X ↣ M ↞ Y` of `E`. Pushing a span of `E` out to a cospan,
and pulling a cospan of `E` back to a span, interchanges admissible subobjects and admissible
quotient objects. This file shows that it identifies Quillen's Q-construction of `E.op` with that
of `E`: the two categories are isomorphic, by functors which are the identity on objects and do
not reverse the direction of morphisms.

Both functors are built with the universal property of the Q-construction,
`TauCeti.ExactStructure.QConstruction.lift`. The Q-morphism of an inflation `i` of `E` goes to the
reversed Q-morphism of the deflation `i.op` of `E.op`, and the reversed Q-morphism of a deflation
`p` of `E` goes to the Q-morphism of the inflation `p.op` of `E.op`. A bicartesian square of `E`
becomes a bicartesian square of `E.op` with the roles of its sides exchanged, which gives the
relations of the universal property.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.opFunctor`: the functor `Q(E) ⥤ Q(E.op)`.
* `TauCeti.ExactStructure.QConstruction.unopFunctor`: the functor `Q(E.op) ⥤ Q(E)`.
* `TauCeti.ExactStructure.QConstruction.opIsoCat`: the isomorphism of categories `Q(E) ≅ Q(E.op)`
  they form.
* `TauCeti.ExactStructure.QConstruction.opEquiv`: the underlying equivalence `Q(E) ≌ Q(E.op)`.

## Main results

* `TauCeti.ExactStructure.QConstruction.opFunctor_comp_unopFunctor` and
  `TauCeti.ExactStructure.QConstruction.unopFunctor_comp_opFunctor`: the two functors are
  mutually inverse on the nose, so `Q(E)` and `Q(E.op)` are isomorphic categories.
* `TauCeti.ExactStructure.QConstruction.opFunctor_map_homMk`: the image of the Q-morphism of a
  span `X ↞ M ↣ Y` is represented by the opposite of any pushout cospan `X ↣ P ↞ Y` of it.
* `TauCeti.ExactStructure.QConstruction.unopFunctor_map_homMk`: dually, the image of a Q-morphism
  of `E.op` is represented by any pullback span of the underlying cospan of `E`.
* `TauCeti.ExactStructure.QConstruction.opFunctor_comp_map` and
  `TauCeti.ExactStructure.QConstruction.unopFunctor_comp_map`: the identification commutes with
  the functors induced by conflation-exact functors.
* `TauCeti.ExactStructure.QConstruction.mono`: every Q-morphism is a monomorphism.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §2, pp. 99--104.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Definition 6.1, p. IV.53, and Elementary properties 6.4, pp. IV.55--IV.56.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Limits

universe v v' u u'

namespace ExactStructure.QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- The functor `Q(E) ⥤ Q(E.op)`, sending `mk E X` to `mk E.op (Opposite.op X)`. It sends the
Q-morphism of an inflation `i` to the reversed Q-morphism of the deflation `i.op` of `E.op`, and
the reversed Q-morphism of a deflation `p` to the Q-morphism of the inflation `p.op` of
`E.op`. -/
-- Exposed, like `TauCeti.ExactStructure.QConstruction.map`, so that `(opFunctor E).obj (mk E X)`
-- reduces to `mk E.op (Opposite.op X)`: the statements below about its values on morphisms
-- need this to elaborate.
@[expose] noncomputable def opFunctor : E.QConstruction ⥤ E.op.QConstruction :=
  lift
    { obj X := mk E.op (Opposite.op X)
      mapInflation i hi := ofDeflation i.op ((E.op_isDeflation_iff i.op).2 hi)
      mapDeflation p hp := ofInflation p.op ((E.op_isInflation_iff p.op).2 hp)
      mapInflation_id X := ofDeflation_id (E := E.op) (Opposite.op X)
      mapInflation_comp i j hi hj := by
        rw [← ofDeflation_comp, ofDeflation_inj, op_comp]
      mapDeflation_id X := ofInflation_id (E := E.op) (Opposite.op X)
      mapDeflation_comp p q hp hq := by
        rw [← ofInflation_comp, ofInflation_inj, op_comp]
      mapInflation_comp_mapDeflation hp hj _ _ sq :=
        (ofInflation_comp_ofDeflation ((E.op_isInflation_iff _).2 hp)
          ((E.op_isDeflation_iff _).2 hj) sq.toIsPushout.op.flip).symm }

/-- The functor `Q(E.op) ⥤ Q(E)`, sending `mk E.op X` to `mk E X.unop`. It sends the Q-morphism of
an inflation `f` of `E.op` to the reversed Q-morphism of the deflation `f.unop` of `E`, and the
reversed Q-morphism of a deflation `f` of `E.op` to the Q-morphism of the inflation `f.unop`
of `E`. -/
-- Exposed for the same reason as `opFunctor`.
@[expose] noncomputable def unopFunctor : E.op.QConstruction ⥤ E.QConstruction :=
  lift
    { obj X := mk E X.unop
      mapInflation f hf := ofDeflation f.unop ((E.op_isInflation_iff f).1 hf)
      mapDeflation f hf := ofInflation f.unop ((E.op_isDeflation_iff f).1 hf)
      mapInflation_id X := ofDeflation_id X.unop
      mapInflation_comp f g hf hg := by
        rw [← ofDeflation_comp, ofDeflation_inj, unop_comp]
      mapDeflation_id X := ofInflation_id X.unop
      mapDeflation_comp f g hf hg := by
        rw [← ofInflation_comp, ofInflation_inj, unop_comp]
      mapInflation_comp_mapDeflation hp hj _ _ sq :=
        (ofInflation_comp_ofDeflation ((E.op_isDeflation_iff _).1 hp)
          ((E.op_isInflation_iff _).1 hj) sq.toIsPushout.unop.flip).symm }

/-- The functor `opFunctor E` sends `mk E X` to `mk E.op (Opposite.op X)`. -/
@[simp]
theorem opFunctor_obj_mk (X : C) : (opFunctor E).obj (mk E X) = mk E.op (Opposite.op X) :=
  rfl

/-- The functor `unopFunctor E` sends `mk E.op X` to `mk E X.unop`. -/
@[simp]
theorem unopFunctor_obj_mk (X : Cᵒᵖ) : (unopFunctor E).obj (mk E.op X) = mk E X.unop :=
  rfl

variable {E}

/-- The functor `opFunctor E` sends the Q-morphism of an inflation `i` to the reversed
Q-morphism of the deflation `i.op` of `E.op`. In particular it does not reverse the direction of
morphisms. -/
@[simp]
theorem opFunctor_map_ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    (opFunctor E).map (ofInflation i hi) =
      ofDeflation i.op ((E.op_isDeflation_iff i.op).2 hi) :=
  lift_map_ofInflation _ i hi

/-- The functor `opFunctor E` sends the reversed Q-morphism of a deflation `p` to the Q-morphism
of the inflation `p.op` of `E.op`. -/
@[simp]
theorem opFunctor_map_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    (opFunctor E).map (ofDeflation p hp) =
      ofInflation p.op ((E.op_isInflation_iff p.op).2 hp) :=
  lift_map_ofDeflation _ p hp

/-- The functor `unopFunctor E` sends the Q-morphism of an inflation `f` of `E.op` to the
reversed Q-morphism of the deflation `f.unop` of `E`. -/
@[simp]
theorem unopFunctor_map_ofInflation {X Y : Cᵒᵖ} (f : X ⟶ Y) (hf : E.op.IsInflation f) :
    (unopFunctor E).map (ofInflation f hf) =
      ofDeflation f.unop ((E.op_isInflation_iff f).1 hf) :=
  lift_map_ofInflation _ f hf

/-- The functor `unopFunctor E` sends the reversed Q-morphism of a deflation `f` of `E.op` to the
Q-morphism of the inflation `f.unop` of `E`. -/
@[simp]
theorem unopFunctor_map_ofDeflation {X Y : Cᵒᵖ} (f : X ⟶ Y) (hf : E.op.IsDeflation f) :
    (unopFunctor E).map (ofDeflation f hf) =
      ofInflation f.unop ((E.op_isDeflation_iff f).1 hf) :=
  lift_map_ofDeflation _ f hf

/-- **Subobjects and quotient objects interchanged.** Let `X ↞ M ↣ Y` be a span with deflation
leg `p` and inflation leg `i`, and let `X ↣ P ↞ Y` be a pushout of it. The functor
`opFunctor E` sends the Q-morphism of the span to the Q-morphism of the opposite span
`op X ↞ op P ↣ op Y` of `E.op`. -/
theorem opFunctor_map_homMk {X Y M P : C} {p : M ⟶ X} (hp : E.IsDeflation p) {i : M ⟶ Y}
    (hi : E.IsInflation i) {i' : X ⟶ P} {p' : Y ⟶ P} (sq : IsPushout p i i' p') :
    (opFunctor E).map (homMk p hp i hi) =
      homMk i'.op
        ((E.op_isDeflation_iff i'.op).2 (E.isStableUnderCobaseChange_inflations.of_isPushout sq hi))
        p'.op ((E.op_isInflation_iff p'.op).2 (E.isDeflation_of_isPushout sq.flip hi hp)) := by
  rw [← ofDeflation_comp_ofInflation, Functor.map_comp, opFunctor_map_ofDeflation,
    opFunctor_map_ofInflation]
  -- The composite is first formed between `mk E.op (Opposite.op X)` and
  -- `mk E.op (Opposite.op Y)`, to which the objects of `opFunctor E` reduce only by unfolding.
  exact (ofInflation_comp_ofDeflation ((E.op_isInflation_iff _).2 hp)
    ((E.op_isDeflation_iff _).2 hi) sq.op.flip).trans (ofDeflation_comp_ofInflation _ _)

/-- **Quotient objects and subobjects interchanged.** Let `X ↞ M ↣ Y` be a span of `E.op`, so
that its legs `f` and `g` are the opposites of an inflation `f.unop : X.unop ↣ M.unop` and a
deflation `g.unop : Y.unop ↠ M.unop` of `E`, and let `X.unop ↞ P ↣ Y.unop` be a pullback of this
cospan. The functor `unopFunctor E` sends the Q-morphism of the span to the Q-morphism of the
pullback span of `E`. -/
theorem unopFunctor_map_homMk {X Y M : Cᵒᵖ} {P : C} {f : M ⟶ X} (hf : E.op.IsDeflation f)
    {g : M ⟶ Y} (hg : E.op.IsInflation g) {a : P ⟶ X.unop} {b : P ⟶ Y.unop}
    (sq : IsPullback a b f.unop g.unop) :
    (unopFunctor E).map (homMk f hf g hg) =
      homMk a (E.isStableUnderBaseChange_deflations.of_isPullback sq.flip
          ((E.op_isInflation_iff g).1 hg))
        b (E.isInflation_of_isPullback sq.flip ((E.op_isDeflation_iff f).1 hf)
          ((E.op_isInflation_iff g).1 hg)) := by
  rw [← ofDeflation_comp_ofInflation, Functor.map_comp, unopFunctor_map_ofDeflation,
    unopFunctor_map_ofInflation]
  -- The composite is first formed between `mk E X.unop` and `mk E Y.unop`, to which the objects
  -- of `unopFunctor E` reduce only by unfolding.
  exact (ofInflation_comp_ofDeflation _ _ sq).trans (ofDeflation_comp_ofInflation _ _)

variable (E)

/-- Passing to the Q-construction of the opposite exact category and back is the identity. -/
theorem opFunctor_comp_unopFunctor : opFunctor E ⋙ unopFunctor E = 𝟭 E.QConstruction :=
  Functor.ext_of_iso (mkNatIso (fun X => Iso.refl (mk E X)) (by simp) (by simp)) (fun _ => rfl)
    fun _ => rfl

/-- Passing from the Q-construction of the opposite exact category to that of the original one
and back is the identity. -/
theorem unopFunctor_comp_opFunctor : unopFunctor E ⋙ opFunctor E = 𝟭 E.op.QConstruction :=
  Functor.ext_of_iso (mkNatIso (fun X => Iso.refl (mk E.op X)) (by simp) (by simp))
    (fun _ => rfl) fun _ => rfl

/-- **The Q-construction of the opposite exact category.** The isomorphism of categories
`Q(E) ≅ Q(E.op)` formed by `opFunctor E` and `unopFunctor E`, which are mutually inverse on the
nose by `opFunctor_comp_unopFunctor` and `unopFunctor_comp_opFunctor`. -/
@[expose, simps]
noncomputable def opIsoCat : IsoCat E.QConstruction E.op.QConstruction where
  functor := opFunctor E
  inverse := unopFunctor E
  unit_eq := (opFunctor_comp_unopFunctor E).symm
  counit_eq := unopFunctor_comp_opFunctor E

/-- The equivalence `Q(E) ≌ Q(E.op)` underlying the isomorphism of categories `opIsoCat E`. -/
@[expose, simps! functor inverse]
noncomputable def opEquiv : E.QConstruction ≌ E.op.QConstruction :=
  (opIsoCat E).toEquivalence

section Mono

variable {E}

/-- The reversed Q-morphism of a deflation is a monomorphism, because `opFunctor E` carries it to
the Q-morphism of an inflation. -/
instance mono_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    Mono (ofDeflation p hp) := by
  have : (opFunctor E).Faithful := (opEquiv E).faithful_functor
  refine (opFunctor E).mono_of_mono_map ?_
  rw [opFunctor_map_ofDeflation]
  exact mono_ofInflation _ _

/-- **Every Q-morphism is a monomorphism.** -/
instance mono {X Y : E.QConstruction} (f : X ⟶ Y) : Mono f := by
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective (X := X.obj) (Y := Y.obj) f
  exact ofDeflation_comp_ofInflation hp hi ▸ mono_comp (ofDeflation p hp) (ofInflation i hi)

end Mono

section Map

variable {E} {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]
  (hF : E.IsConflationExact E' F)

/-- The identification of `Q(E)` with `Q(E.op)` commutes with the functors induced by a
conflation-exact functor `F` and its opposite. -/
theorem opFunctor_comp_map : opFunctor E ⋙ map hF.op = map hF ⋙ opFunctor E' :=
  Functor.ext_of_iso
    (mkNatIso (fun X => Iso.refl (mk E'.op (Opposite.op (F.obj X)))) (by simp) (by simp))
    (fun _ => rfl) fun _ => rfl

/-- The identification of `Q(E.op)` with `Q(E)` commutes with the functors induced by a
conflation-exact functor `F` and its opposite. -/
theorem unopFunctor_comp_map : unopFunctor E ⋙ map hF = map hF.op ⋙ unopFunctor E' :=
  Functor.ext_of_iso
    (mkNatIso (fun X => Iso.refl (mk E' (F.obj X.unop))) (by simp) (by simp))
    (fun _ => rfl) fun _ => rfl

end Map

end ExactStructure.QConstruction

end TauCeti
