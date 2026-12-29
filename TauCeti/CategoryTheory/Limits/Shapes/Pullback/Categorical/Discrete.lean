/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Categorical pullbacks of discrete categories

Let `F : A ⥤ B` and `G : C ⥤ B` be functors, and suppose that `A` and `C` are equivalent to the
discrete categories on types `X` and `Y`. An object of the categorical pullback `F ⊡ G` is then
given up to a unique isomorphism by `x : X`, `y : Y` and an isomorphism in `B` between the images of
`x` and `y`, and there are no other morphisms. So if all these sets of isomorphisms are identified
with one type `W`, then `F ⊡ G` is equivalent to the discrete category on `X × Y × W`.

That `F ⊡ G` is itself discrete when `A` and `C` are is
`CategoryTheory.Limits.CategoricalPullback.isDiscrete`, in
`TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid`; here `A` and `C` need only be
equivalent to discrete categories.

For example, this applies to two maps from sets to the classifying groupoid of a group `W`.

## Main definitions

* `CategoryTheory.Limits.CategoricalPullback.ofDiscrete`: the functor from the discrete category on
  `X × Y × W` to `F ⊡ G`.
* `CategoryTheory.Limits.CategoricalPullback.discreteEquivalence`: the equivalence given by it when
  `A` and `C` are equivalent to the discrete categories on `X` and `Y`.

## Main results

* `CategoryTheory.Limits.CategoricalPullback.discreteEquivalence_inverse_obj`: the triple
  `(x, y, w)` that the inverse equivalence attaches to an object of `F ⊡ G`.
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  {X Y W : Type*} (P : Discrete X ⥤ A) (Q : Discrete Y ⥤ C) (F : A ⥤ B) (G : C ⥤ B)
  (Φ : ∀ x y, (F.obj (P.obj ⟨x⟩) ≅ G.obj (Q.obj ⟨y⟩)) ≃ W)

/-- The functor sending `(x, y, w)` to the images of `x` and `y`, with the isomorphism labelled by
`w`. -/
-- The components of the image of an object must reduce in the statements about them.
@[expose] def ofDiscrete : Discrete (X × Y × W) ⥤ F ⊡ G :=
  Discrete.functor fun x ↦ ⟨P.obj ⟨x.1⟩, Q.obj ⟨x.2.1⟩, (Φ x.1 x.2.1).symm x.2.2⟩

@[simp]
theorem ofDiscrete_obj_fst (x : Discrete (X × Y × W)) :
    ((ofDiscrete P Q F G Φ).obj x).fst = P.obj ⟨x.as.1⟩ :=
  (rfl)

@[simp]
theorem ofDiscrete_obj_snd (x : Discrete (X × Y × W)) :
    ((ofDiscrete P Q F G Φ).obj x).snd = Q.obj ⟨x.as.2.1⟩ :=
  (rfl)

@[simp]
theorem ofDiscrete_obj_iso (x : Discrete (X × Y × W)) :
    ((ofDiscrete P Q F G Φ).obj x).iso = (Φ x.as.1 x.as.2.1).symm x.as.2.2 :=
  (rfl)

/-- Morphisms between the images of `(x, y, w)` and `(x', y', w')` come from equalities, because
this holds for `P` and `Q`. -/
instance full_ofDiscrete [P.Full] [Q.Full] : (ofDiscrete P Q F G Φ).Full where
  map_surjective {x x'} f := by
    obtain ⟨x, y, w⟩ := x
    obtain ⟨x', y', w'⟩ := x'
    obtain ⟨p, hp⟩ : ∃ p : Discrete.mk x ⟶ ⟨x'⟩, P.map p = f.fst := P.map_surjective f.fst
    obtain ⟨q, hq⟩ : ∃ q : Discrete.mk y ⟶ ⟨y'⟩, Q.map q = f.snd := Q.map_surjective f.snd
    have hw : F.map (P.map p) ≫ ((Φ x' y').symm w').hom =
        ((Φ x y).symm w).hom ≫ G.map (Q.map q) := by
      rw [hp, hq]
      exact f.w
    obtain rfl : x = x' := Discrete.eq_of_hom p
    obtain rfl : y = y' := Discrete.eq_of_hom q
    obtain rfl := Subsingleton.elim p (𝟙 _)
    obtain rfl := Subsingleton.elim q (𝟙 _)
    simp only [Functor.map_id, Category.id_comp, Category.comp_id] at hw
    obtain rfl : w' = w := (Φ x y).symm.injective (Iso.ext hw)
    refine ⟨𝟙 _, ?_⟩
    rw [Functor.map_id]
    exact hom_ext ((P.map_id _).symm.trans hp) ((Q.map_id _).symm.trans hq)

variable {P Q F G} in
/-- An object `a` of `F ⊡ G` whose components are isomorphic to the images of `x` and `y` is
isomorphic to the image of `(x, y, w)`, where `w` labels the isomorphism between the images of `x`
and `y` obtained from that of `a`. -/
theorem nonempty_ofDiscrete_obj_iso {a : F ⊡ G} {x : X} {y : Y} (i : P.obj ⟨x⟩ ≅ a.fst)
    (j : Q.obj ⟨y⟩ ≅ a.snd) :
    Nonempty ((ofDiscrete P Q F G Φ).obj
      ⟨x, y, Φ x y (F.mapIso i ≪≫ a.iso ≪≫ G.mapIso j.symm)⟩ ≅ a) :=
  have w : F.map i.hom ≫ a.iso.hom =
      ((Φ x y).symm (Φ x y (F.mapIso i ≪≫ a.iso ≪≫ G.mapIso j.symm))).hom ≫ G.map j.hom := by
    rw [Equiv.symm_apply_apply]
    simp [← G.map_comp]
  ⟨mkIso i j w⟩

instance essSurj_ofDiscrete [P.EssSurj] [Q.EssSurj] : (ofDiscrete P Q F G Φ).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨x⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage P a.fst
    obtain ⟨⟨y⟩, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage Q a.snd
    exact ⟨_, nonempty_ofDiscrete_obj_iso Φ i j⟩

/-- The functor `ofDiscrete` is an equivalence when `P` and `Q` are. -/
instance isEquivalence_ofDiscrete [P.IsEquivalence] [Q.IsEquivalence] :
    (ofDiscrete P Q F G Φ).IsEquivalence where

/-- **A categorical pullback of categories equivalent to discrete ones is equivalent to a discrete
category.** If `P` and `Q` are equivalences from the discrete categories on `X` and `Y`, and `Φ`
identifies all sets of isomorphisms between the images in `B` of `x : X` and `y : Y` with one type
`W`, then the categorical pullback `F ⊡ G` is equivalent to the discrete category on
`X × Y × W`. -/
noncomputable def discreteEquivalence [P.IsEquivalence] [Q.IsEquivalence] :
    Discrete (X × Y × W) ≌ F ⊡ G :=
  (ofDiscrete P Q F G Φ).asEquivalence

@[simp]
theorem discreteEquivalence_functor [P.IsEquivalence] [Q.IsEquivalence] :
    (discreteEquivalence P Q F G Φ).functor = ofDiscrete P Q F G Φ :=
  (rfl)

variable {P Q F G} in
/-- The inverse equivalence sends an object `a` whose components are isomorphic to the images of `x`
and `y` to `(x, y, w)`, where `w` labels the isomorphism between the images of `x` and `y` obtained
from that of `a`. -/
theorem discreteEquivalence_inverse_obj [P.IsEquivalence] [Q.IsEquivalence] {a : F ⊡ G} {x : X}
    {y : Y} (i : P.obj ⟨x⟩ ≅ a.fst) (j : Q.obj ⟨y⟩ ≅ a.snd) :
    (discreteEquivalence P Q F G Φ).inverse.obj a =
      ⟨x, y, Φ x y (F.mapIso i ≪≫ a.iso ≪≫ G.mapIso j.symm)⟩ :=
  have ⟨k⟩ := nonempty_ofDiscrete_obj_iso Φ i j
  Discrete.ext <| Discrete.eq_of_hom <|
    (discreteEquivalence P Q F G Φ).inverse.map k.inv ≫
      (discreteEquivalence P Q F G Φ).unitIso.inv.app _

end CategoryTheory.Limits.CategoricalPullback
