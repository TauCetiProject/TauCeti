/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Prelax
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Basic
public import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Structure-preserving maps of semistrict monoidal 2-categories

A structure-preserving map `F : B ⥤ C` of semistrict monoidal 2-categories (a homomorphism of
Gray monoids) is a strict 2-functor which strictly preserves the tensor product of objects and
its unit, left and right tensoring of 1- and 2-morphisms by objects, and the tensorator:
`F (s ⊠ t) = F s ⊠ F t`, `F (s ⊠ g) = F s ⊠ F g`, `F (f ⊠ t) = F f ⊠ F t`, the same on
2-morphisms, and `F (tensorator f g) = tensorator (F f) (F g)`.

Since `F (s ⊠ t) = F s ⊠ F t` holds only as a propositional equality of objects, the equations
for 1- and 2-morphisms are heterogeneous equalities, as in the definition of
`TauCeti.SemistrictMonoidal`. They are assembled into equalities of strict
2-functors: `F` intertwines left and right tensoring by `s` with left and right tensoring by
`F s` (`TauCeti.SemistrictMonoidalFunctor.tensorLeft_comp` and
`TauCeti.SemistrictMonoidalFunctor.tensorRight_comp`).

Structure-preserving maps contain the identity and are closed under composition, which is
associative and unital. Preservation of the tensorator is not implied by the other conditions:
in the one-object semistrict monoidal 2-category of braids modulo exponent sum, scaling the
exponents by an integer other than the square of the scaling of the strands commutes with
tensoring (`TauCeti.BraidExponent.tensorLeft_comp_scale` and
`TauCeti.BraidExponent.tensorRight_comp_scale`) but underlies no structure-preserving map
(`TauCeti.BraidExponent.exists_toStrictPseudofunctor_eq_scale_iff`).

## Main definitions

* `TauCeti.SemistrictMonoidalFunctor B C`: structure-preserving maps from `B` to `C`.
* `TauCeti.SemistrictMonoidalFunctor.id` and `TauCeti.SemistrictMonoidalFunctor.comp`: the
  identity and the composite (first `F`, then `G`) of structure-preserving maps.

## References

* J. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1.
* C. Schommer-Pries, *The classification of two-dimensional extended topological field
  theories*, arXiv:1112.1000v2, §2.3.
-/

public section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace TauCeti

open CategoryTheory Bicategory SemistrictMonoidal

variable (B : Type u₁) [Bicategory.{w₁, v₁} B] [SemistrictMonoidal B]
  (C : Type u₂) [Bicategory.{w₂, v₂} C] [SemistrictMonoidal C]
  (D : Type u₃) [Bicategory.{w₃, v₃} D] [SemistrictMonoidal D]

/-- A structure-preserving map of semistrict monoidal 2-categories: a strict 2-functor which
strictly preserves the tensor product of objects and its unit, left and right tensoring of
1- and 2-morphisms by objects, and the tensorator. The equations for 1- and 2-morphisms hold up
to the equality `obj (s ⊠ t) = obj s ⊠ obj t` of their endpoints, so they are heterogeneous
equalities. -/
structure SemistrictMonoidalFunctor extends StrictPseudofunctor B C where
  obj_tensorObj (s t : B) : obj (s ⊠ t) = obj s ⊠ obj t
  obj_tensorUnit : obj tensorUnit = tensorUnit
  map_tensorLeftMap (s : B) {t t' : B} (g : t ⟶ t') :
    map (tensorLeftMap s g) ≍ tensorLeftMap (obj s) (map g)
  map_tensorRightMap {s s' : B} (f : s ⟶ s') (t : B) :
    map (tensorRightMap f t) ≍ tensorRightMap (map f) (obj t)
  map₂_tensorLeftMap₂ (s : B) {t t' : B} {g g' : t ⟶ t'} (η : g ⟶ g') :
    map₂ (tensorLeftMap₂ s η) ≍ tensorLeftMap₂ (obj s) (map₂ η)
  map₂_tensorRightMap₂ {s s' : B} {f f' : s ⟶ s'} (η : f ⟶ f') (t : B) :
    map₂ (tensorRightMap₂ η t) ≍ tensorRightMap₂ (map₂ η) (obj t)
  map₂_tensorator_hom {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    map₂ (tensorator f g).hom ≍ (tensorator (map f) (map g)).hom

namespace SemistrictMonoidalFunctor

attribute [simp] obj_tensorObj obj_tensorUnit

variable {B C D}

/-- Structure-preserving maps with the same underlying strict 2-functor are equal. -/
@[ext]
theorem ext {F G : SemistrictMonoidalFunctor B C}
    (h : F.toStrictPseudofunctor = G.toStrictPseudofunctor) : F = G := by
  cases F
  cases G
  cases h
  rfl

section Tensor

variable (F : SemistrictMonoidalFunctor B C)

/-- A structure-preserving map intertwines left tensoring by `s` with left tensoring by
`F s`: `F (s ⊠ -) = F s ⊠ F (-)`. -/
theorem tensorLeft_comp (s : B) :
    (tensorLeft s).comp F.toStrictPseudofunctor =
      F.toStrictPseudofunctor.comp (tensorLeft (F.obj s)) :=
  StrictPseudofunctor.hext (F.obj_tensorObj s) (F.map_tensorLeftMap s)
    (F.map₂_tensorLeftMap₂ s)

/-- A structure-preserving map intertwines right tensoring by `t` with right tensoring by
`F t`: `F (- ⊠ t) = F (-) ⊠ F t`. -/
theorem tensorRight_comp (t : B) :
    (tensorRight t).comp F.toStrictPseudofunctor =
      F.toStrictPseudofunctor.comp (tensorRight (F.obj t)) :=
  StrictPseudofunctor.hext (fun s ↦ F.obj_tensorObj s t) (fun f ↦ F.map_tensorRightMap f t)
    (fun η ↦ F.map₂_tensorRightMap₂ η t)

/-- A structure-preserving map sends the source `(s ⊠ g) ≫ (f ⊠ t')` of the tensorator of `f`
and `g` to the source of the tensorator of `F f` and `F g`. -/
theorem map_tensorLeftMap_comp_tensorRightMap {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    F.map (tensorLeftMap s g ≫ tensorRightMap f t') ≍
      tensorLeftMap (F.obj s) (F.map g) ≫ tensorRightMap (F.map f) (F.obj t') := by
  rw [F.map_comp]
  exact heq_comp (F.obj_tensorObj s s') (F.obj_tensorObj s t') (F.obj_tensorObj t t')
    (F.map_tensorLeftMap s g) (F.map_tensorRightMap f t')

/-- A structure-preserving map sends the target `(f ⊠ s') ≫ (t ⊠ g)` of the tensorator of `f`
and `g` to the target of the tensorator of `F f` and `F g`. -/
theorem map_tensorRightMap_comp_tensorLeftMap {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    F.map (tensorRightMap f s' ≫ tensorLeftMap t g) ≍
      tensorRightMap (F.map f) (F.obj s') ≫ tensorLeftMap (F.obj t) (F.map g) := by
  rw [F.map_comp]
  exact heq_comp (F.obj_tensorObj s s') (F.obj_tensorObj t s') (F.obj_tensorObj t t')
    (F.map_tensorRightMap f s') (F.map_tensorLeftMap t g)

/-- A structure-preserving map preserves the inverse tensorator. -/
theorem map₂_tensorator_inv {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    F.map₂ (tensorator f g).inv ≍ (tensorator (F.map f) (F.map g)).inv := by
  -- Both sides are the inverses of heterogeneously equal isomorphisms.
  have key : ∀ {a b : C} (_ : F.obj (s ⊠ s') = a) (_ : F.obj (t ⊠ t') = b) {x y : a ⟶ b}
      (e : x ≅ y), F.map (tensorLeftMap s g ≫ tensorRightMap f t') ≍ x →
        F.map (tensorRightMap f s' ≫ tensorLeftMap t g) ≍ y →
        F.map₂ (tensorator f g).hom ≍ e.hom → F.map₂ (tensorator f g).inv ≍ e.inv := by
    rintro a b rfl rfl x y e hx hy he
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hy
    obtain rfl : F.map₂Iso (tensorator f g) = e := Iso.ext (eq_of_heq he)
    rfl
  exact key (F.obj_tensorObj s s') (F.obj_tensorObj t t') _
    (F.map_tensorLeftMap_comp_tensorRightMap f g) (F.map_tensorRightMap_comp_tensorLeftMap f g)
    (F.map₂_tensorator_hom f g)

end Tensor

variable (B) in
/-- The identity structure-preserving map. -/
def id : SemistrictMonoidalFunctor B B where
  toStrictPseudofunctor := StrictPseudofunctor.id B
  obj_tensorObj _ _ := rfl
  obj_tensorUnit := rfl
  map_tensorLeftMap _ _ _ _ := HEq.rfl
  map_tensorRightMap _ _ := HEq.rfl
  map₂_tensorLeftMap₂ _ _ _ _ _ _ := HEq.rfl
  map₂_tensorRightMap₂ _ _ := HEq.rfl
  map₂_tensorator_hom _ _ := HEq.rfl

/-- The composite of two structure-preserving maps, first `F` and then `G`. -/
def comp (F : SemistrictMonoidalFunctor B C) (G : SemistrictMonoidalFunctor C D) :
    SemistrictMonoidalFunctor B D where
  toStrictPseudofunctor := F.toStrictPseudofunctor.comp G.toStrictPseudofunctor
  obj_tensorObj s t := by simp
  obj_tensorUnit := by simp
  map_tensorLeftMap s _ _ g :=
    (G.map_congr_heq (F.obj_tensorObj s _) (F.obj_tensorObj s _)
      (F.map_tensorLeftMap s g)).trans (G.map_tensorLeftMap (F.obj s) (F.map g))
  map_tensorRightMap f t :=
    (G.map_congr_heq (F.obj_tensorObj _ t) (F.obj_tensorObj _ t)
      (F.map_tensorRightMap f t)).trans (G.map_tensorRightMap (F.map f) (F.obj t))
  map₂_tensorLeftMap₂ s _ _ _ _ η :=
    (G.map₂_congr_heq (F.obj_tensorObj s _) (F.obj_tensorObj s _) (F.map_tensorLeftMap s _)
      (F.map_tensorLeftMap s _) (F.map₂_tensorLeftMap₂ s η)).trans
      (G.map₂_tensorLeftMap₂ (F.obj s) (F.map₂ η))
  map₂_tensorRightMap₂ η t :=
    (G.map₂_congr_heq (F.obj_tensorObj _ t) (F.obj_tensorObj _ t) (F.map_tensorRightMap _ t)
      (F.map_tensorRightMap _ t) (F.map₂_tensorRightMap₂ η t)).trans
      (G.map₂_tensorRightMap₂ (F.map₂ η) (F.obj t))
  map₂_tensorator_hom {s t s' t'} f g :=
    (G.map₂_congr_heq (F.obj_tensorObj s s') (F.obj_tensorObj t t')
      (F.map_tensorLeftMap_comp_tensorRightMap f g) (F.map_tensorRightMap_comp_tensorLeftMap f g)
      (F.map₂_tensorator_hom f g)).trans (G.map₂_tensorator_hom (F.map f) (F.map g))

@[simp]
theorem id_toStrictPseudofunctor :
    (id B).toStrictPseudofunctor = StrictPseudofunctor.id B :=
  (rfl)

@[simp]
theorem comp_toStrictPseudofunctor (F : SemistrictMonoidalFunctor B C)
    (G : SemistrictMonoidalFunctor C D) :
    (F.comp G).toStrictPseudofunctor = F.toStrictPseudofunctor.comp G.toStrictPseudofunctor :=
  (rfl)

@[simp]
theorem id_comp (F : SemistrictMonoidalFunctor B C) : (id B).comp F = F :=
  ext (StrictPseudofunctor.ext rfl)

@[simp]
theorem comp_id (F : SemistrictMonoidalFunctor B C) : F.comp (id C) = F :=
  ext (StrictPseudofunctor.ext rfl)

theorem comp_assoc {E : Type u₄} [Bicategory.{w₄, v₄} E] [SemistrictMonoidal E]
    (F : SemistrictMonoidalFunctor B C) (G : SemistrictMonoidalFunctor C D)
    (H : SemistrictMonoidalFunctor D E) : (F.comp G).comp H = F.comp (G.comp H) :=
  ext (StrictPseudofunctor.ext rfl)

end SemistrictMonoidalFunctor

end TauCeti
