/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import TauCeti.CategoryTheory.Iso.HEq
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Semistrict monoidal 2-categories

A semistrict monoidal 2-category, or Gray monoid, is a strict 2-category `B` with a strictly
associative and unital tensor product of objects, together with strict 2-functors `s ⊠ -` and
`- ⊠ t` of left and right tensoring by an object. The two orders of tensoring independent
1-morphisms `f : s ⟶ t` and `g : s' ⟶ t'` are compared by a specified invertible 2-morphism,
the tensorator

`(s ⊠ g) ≫ (f ⊠ t') ≅ (f ⊠ s') ≫ (t ⊠ g)`,

which is natural, compatible with composition in each variable and with tensoring by objects.
The composition normal forms `tensorator_hom_comp_left_heq`, `tensorator_hom_comp_right_heq`,
`tensorator_inv_comp_left_heq` and `tensorator_inv_comp_right_heq` omit the outer equality
transports and retain the associator between elementary crossings. These forms can be whiskered
into longer tensor comparisons.
Semistrictness does not make the tensorator an identity: for a one-object Gray monoid it is a
braiding.

`TauCeti.SemistrictMonoidal` records this structure on a Mathlib bicategory, including its
strictness (`Bicategory.Strict`), in the left and right tensoring presentation, with the
tensorator from `s ⊠ g` followed by `f ⊠ t'` to `f ⊠ s'` followed by `t ⊠ g`. Composition is
diagrammatic throughout, as in Mathlib's bicategories. The equations relating tensoring by
`s ⊠ t` with tensoring by `s` and by `t` compare 1- and 2-morphisms whose endpoints agree only up
to the associativity of the object tensor; they are stated as heterogeneous equalities, and
assembled into equalities of strict 2-functors in
`TauCeti.SemistrictMonoidal.tensorLeft_tensorObj` and its companions.

The tensoring operations and the tensorator respect heterogeneous equality of their arguments
(`TauCeti.SemistrictMonoidal.tensorLeftMap_congr_heq` and its companions). The sources and targets
of the three compatibilities of the tensorator with tensoring by objects agree up to associativity
of the object tensor (`TauCeti.SemistrictMonoidal.tensorator_tensorLeftMap_source_heq` and its
companions); these are the boundaries of the corresponding laws for the inverse tensorator.

The tensorator of a pair in which either 1-morphism is an identity is the identity, up to the strict
unit laws (`TauCeti.SemistrictMonoidal.tensorator_hom_id_left` and
`TauCeti.SemistrictMonoidal.tensorator_hom_id_right`); this is a consequence of the axioms.

## References

* M. Kapranov, V. Voevodsky, *2-categories and Zamolodchikov tetrahedra equations*, §4.
* J. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1, Definition 2.
* C. Schommer-Pries, *The classification of two-dimensional extended topological field
  theories*, arXiv:1112.1000v2, Definition 2.26.
* F. Goertz, L. Marino, P. Wedrich, *Monoidal 2-categories from foam evaluation*,
  arXiv:2602.11120v1, Construction 4.28.
-/

public section

universe w v u

namespace TauCeti

open CategoryTheory Bicategory

/-- A semistrict monoidal structure, or Gray monoid structure, on a bicategory `B`. It includes
the strictness of `B`.

The data are a tensor product `tensorObj s t` of objects with unit `tensorUnit`, left and right
tensoring `tensorLeftMap s g` and `tensorRightMap f t` of 1-morphisms by objects, their actions
`tensorLeftMap₂` and `tensorRightMap₂` on 2-morphisms, and the invertible tensorator
`tensorLeftMap s g ≫ tensorRightMap f t' ≅ tensorRightMap f s' ≫ tensorLeftMap t g` for
`f : s ⟶ t` and `g : s' ⟶ t'`.

The axioms say that left and right tensoring by each object are strict 2-functors, that the object
tensor is a monoid, and that tensoring by the unit is the identity. Left tensoring by `s ⊠ t`
is left tensoring by `t` followed by `s`; right tensoring by `s ⊠ t` is right tensoring by `s`
followed by `t`. Left and right tensoring commute (as heterogeneous equalities). The tensorator
is natural, compatible with composition in each variable and with tensoring by objects. -/
class SemistrictMonoidal (B : Type u) [Bicategory.{w, v} B] extends Bicategory.Strict B where
  /-- The tensor product of two objects. -/
  tensorObj : B → B → B
  /-- The tensor unit. -/
  tensorUnit : B
  /-- Left tensoring `s ⊠ g` of a 1-morphism `g` by an object `s`. -/
  tensorLeftMap (s : B) {t t' : B} (g : t ⟶ t') : tensorObj s t ⟶ tensorObj s t'
  /-- Right tensoring `f ⊠ t` of a 1-morphism `f` by an object `t`. -/
  tensorRightMap {s s' : B} (f : s ⟶ s') (t : B) : tensorObj s t ⟶ tensorObj s' t
  /-- Left tensoring of a 2-morphism by an object. -/
  tensorLeftMap₂ (s : B) {t t' : B} {g g' : t ⟶ t'} (η : g ⟶ g') :
    tensorLeftMap s g ⟶ tensorLeftMap s g'
  /-- Right tensoring of a 2-morphism by an object. -/
  tensorRightMap₂ {s s' : B} {f f' : s ⟶ s'} (η : f ⟶ f') (t : B) :
    tensorRightMap f t ⟶ tensorRightMap f' t
  /-- The tensorator, interchanging two independent 1-morphisms. -/
  tensorator {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    tensorLeftMap s g ≫ tensorRightMap f t' ≅ tensorRightMap f s' ≫ tensorLeftMap t g
  tensorLeftMap₂_id (s : B) {t t' : B} (g : t ⟶ t') : tensorLeftMap₂ s (𝟙 g) = 𝟙 _ := by
    cat_disch
  tensorLeftMap₂_comp (s : B) {t t' : B} {g g' g'' : t ⟶ t'} (η : g ⟶ g') (θ : g' ⟶ g'') :
    tensorLeftMap₂ s (η ≫ θ) = tensorLeftMap₂ s η ≫ tensorLeftMap₂ s θ := by cat_disch
  tensorLeftMap_id (s t : B) : tensorLeftMap s (𝟙 t) = 𝟙 (tensorObj s t) := by cat_disch
  tensorLeftMap_comp (s : B) {t t' t'' : B} (g : t ⟶ t') (g' : t' ⟶ t'') :
    tensorLeftMap s (g ≫ g') = tensorLeftMap s g ≫ tensorLeftMap s g' := by cat_disch
  tensorLeftMap₂_whiskerLeft (s : B) {t t' t'' : B} (g : t ⟶ t') {h h' : t' ⟶ t''}
      (η : h ⟶ h') :
    tensorLeftMap₂ s (g ◁ η) = eqToHom (tensorLeftMap_comp s g h) ≫
      tensorLeftMap s g ◁ tensorLeftMap₂ s η ≫ eqToHom (tensorLeftMap_comp s g h').symm := by
    cat_disch
  tensorLeftMap₂_whiskerRight (s : B) {t t' t'' : B} {g g' : t ⟶ t'} (η : g ⟶ g')
      (h : t' ⟶ t'') :
    tensorLeftMap₂ s (η ▷ h) = eqToHom (tensorLeftMap_comp s g h) ≫
      tensorLeftMap₂ s η ▷ tensorLeftMap s h ≫ eqToHom (tensorLeftMap_comp s g' h).symm := by
    cat_disch
  tensorRightMap₂_id {s s' : B} (f : s ⟶ s') (t : B) : tensorRightMap₂ (𝟙 f) t = 𝟙 _ := by
    cat_disch
  tensorRightMap₂_comp {s s' : B} {f f' f'' : s ⟶ s'} (η : f ⟶ f') (θ : f' ⟶ f'') (t : B) :
    tensorRightMap₂ (η ≫ θ) t = tensorRightMap₂ η t ≫ tensorRightMap₂ θ t := by cat_disch
  tensorRightMap_id (s t : B) : tensorRightMap (𝟙 s) t = 𝟙 (tensorObj s t) := by cat_disch
  tensorRightMap_comp {s s' s'' : B} (f : s ⟶ s') (f' : s' ⟶ s'') (t : B) :
    tensorRightMap (f ≫ f') t = tensorRightMap f t ≫ tensorRightMap f' t := by cat_disch
  tensorRightMap₂_whiskerLeft {s s' s'' : B} (f : s ⟶ s') {h h' : s' ⟶ s''} (η : h ⟶ h')
      (t : B) :
    tensorRightMap₂ (f ◁ η) t = eqToHom (tensorRightMap_comp f h t) ≫
      tensorRightMap f t ◁ tensorRightMap₂ η t ≫ eqToHom (tensorRightMap_comp f h' t).symm := by
    cat_disch
  tensorRightMap₂_whiskerRight {s s' s'' : B} {f f' : s ⟶ s'} (η : f ⟶ f') (h : s' ⟶ s'')
      (t : B) :
    tensorRightMap₂ (η ▷ h) t = eqToHom (tensorRightMap_comp f h t) ≫
      tensorRightMap₂ η t ▷ tensorRightMap h t ≫ eqToHom (tensorRightMap_comp f' h t).symm := by
    cat_disch
  tensorObj_assoc (s t u : B) : tensorObj (tensorObj s t) u = tensorObj s (tensorObj t u)
  tensorUnit_tensorObj (t : B) : tensorObj tensorUnit t = t
  tensorObj_tensorUnit (s : B) : tensorObj s tensorUnit = s
  tensorLeftMap_tensorUnit {t t' : B} (g : t ⟶ t') : tensorLeftMap tensorUnit g ≍ g
  tensorLeftMap₂_tensorUnit {t t' : B} {g g' : t ⟶ t'} (η : g ⟶ g') :
    tensorLeftMap₂ tensorUnit η ≍ η
  tensorRightMap_tensorUnit {s s' : B} (f : s ⟶ s') : tensorRightMap f tensorUnit ≍ f
  tensorRightMap₂_tensorUnit {s s' : B} {f f' : s ⟶ s'} (η : f ⟶ f') :
    tensorRightMap₂ η tensorUnit ≍ η
  tensorLeftMap_tensorObj (s t : B) {u u' : B} (g : u ⟶ u') :
    tensorLeftMap (tensorObj s t) g ≍ tensorLeftMap s (tensorLeftMap t g)
  tensorLeftMap₂_tensorObj (s t : B) {u u' : B} {g g' : u ⟶ u'} (η : g ⟶ g') :
    tensorLeftMap₂ (tensorObj s t) η ≍ tensorLeftMap₂ s (tensorLeftMap₂ t η)
  tensorLeftMap_tensorRightMap (s : B) {t t' : B} (g : t ⟶ t') (u : B) :
    tensorLeftMap s (tensorRightMap g u) ≍ tensorRightMap (tensorLeftMap s g) u
  tensorLeftMap₂_tensorRightMap₂ (s : B) {t t' : B} {g g' : t ⟶ t'} (η : g ⟶ g') (u : B) :
    tensorLeftMap₂ s (tensorRightMap₂ η u) ≍ tensorRightMap₂ (tensorLeftMap₂ s η) u
  tensorRightMap_tensorObj {s s' : B} (f : s ⟶ s') (t u : B) :
    tensorRightMap f (tensorObj t u) ≍ tensorRightMap (tensorRightMap f t) u
  tensorRightMap₂_tensorObj {s s' : B} {f f' : s ⟶ s'} (η : f ⟶ f') (t u : B) :
    tensorRightMap₂ η (tensorObj t u) ≍ tensorRightMap₂ (tensorRightMap₂ η t) u
  tensorator_hom_naturality_left {s t s' t' : B} {f f' : s ⟶ t} (η : f ⟶ f') (g : s' ⟶ t') :
    tensorLeftMap s g ◁ tensorRightMap₂ η t' ≫ (tensorator f' g).hom =
      (tensorator f g).hom ≫ tensorRightMap₂ η s' ▷ tensorLeftMap t g
  tensorator_hom_naturality_right {s t s' t' : B} (f : s ⟶ t) {g g' : s' ⟶ t'} (θ : g ⟶ g') :
    tensorLeftMap₂ s θ ▷ tensorRightMap f t' ≫ (tensorator f g').hom =
      (tensorator f g).hom ≫ tensorRightMap f s' ◁ tensorLeftMap₂ t θ
  tensorator_hom_comp_left {s t u s' t' : B} (f₁ : s ⟶ t) (f₂ : t ⟶ u) (g : s' ⟶ t') :
    (tensorator (f₁ ≫ f₂) g).hom =
      tensorLeftMap s g ◁ eqToHom (tensorRightMap_comp f₁ f₂ t') ≫
        (α_ _ _ _).inv ≫ (tensorator f₁ g).hom ▷ tensorRightMap f₂ t' ≫ (α_ _ _ _).hom ≫
          tensorRightMap f₁ s' ◁ (tensorator f₂ g).hom ≫ (α_ _ _ _).inv ≫
            eqToHom (tensorRightMap_comp f₁ f₂ s').symm ▷ tensorLeftMap u g
  tensorator_hom_comp_right {s t s' t' u' : B} (f : s ⟶ t) (g₁ : s' ⟶ t') (g₂ : t' ⟶ u') :
    (tensorator f (g₁ ≫ g₂)).hom =
      eqToHom (tensorLeftMap_comp s g₁ g₂) ▷ tensorRightMap f u' ≫
        (α_ _ _ _).hom ≫ tensorLeftMap s g₁ ◁ (tensorator f g₂).hom ≫ (α_ _ _ _).inv ≫
          (tensorator f g₁).hom ▷ tensorLeftMap t g₂ ≫ (α_ _ _ _).hom ≫
            tensorRightMap f s' ◁ eqToHom (tensorLeftMap_comp t g₁ g₂).symm
  tensorator_hom_tensorLeftMap (a : B) {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    (tensorator (tensorLeftMap a f) g).hom ≍ tensorLeftMap₂ a (tensorator f g).hom
  tensorator_hom_tensorRightMap_left {s t : B} (f : s ⟶ t) (b : B) {s' t' : B}
      (g : s' ⟶ t') :
    (tensorator (tensorRightMap f b) g).hom ≍ (tensorator f (tensorLeftMap b g)).hom
  tensorator_hom_tensorRightMap_right {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') (b : B) :
    (tensorator f (tensorRightMap g b)).hom ≍ tensorRightMap₂ (tensorator f g).hom b

namespace SemistrictMonoidal

attribute [simp] tensorLeftMap₂_id tensorLeftMap₂_comp tensorLeftMap_id tensorLeftMap_comp
  tensorRightMap₂_id tensorRightMap₂_comp tensorRightMap_id tensorRightMap_comp
  tensorObj_assoc tensorUnit_tensorObj tensorObj_tensorUnit

attribute [reassoc] tensorator_hom_naturality_left tensorator_hom_naturality_right

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B]

@[inherit_doc] scoped infixr:70 " ⊠ " => SemistrictMonoidal.tensorObj

/-- Left tensoring by an object `s`, the strict 2-functor `s ⊠ -`. -/
@[expose] def tensorLeft (s : B) : StrictPseudofunctor B B :=
  .mk'' { obj := tensorObj s
          map := tensorLeftMap s
          map₂ := tensorLeftMap₂ s
          map₂_id := tensorLeftMap₂_id s
          map₂_comp := tensorLeftMap₂_comp s
          map_id := tensorLeftMap_id s
          map_comp := tensorLeftMap_comp s
          map₂_whisker_left := tensorLeftMap₂_whiskerLeft s
          map₂_whisker_right := tensorLeftMap₂_whiskerRight s }

/-- Right tensoring by an object `t`, the strict 2-functor `- ⊠ t`. -/
@[expose] def tensorRight (t : B) : StrictPseudofunctor B B :=
  .mk'' { obj := (· ⊠ t)
          map f := tensorRightMap f t
          map₂ η := tensorRightMap₂ η t
          map₂_id f := tensorRightMap₂_id f t
          map₂_comp η θ := tensorRightMap₂_comp η θ t
          map_id s := tensorRightMap_id s t
          map_comp f f' := tensorRightMap_comp f f' t
          map₂_whisker_left f _ _ η := tensorRightMap₂_whiskerLeft f η t
          map₂_whisker_right η h := tensorRightMap₂_whiskerRight η h t }

@[simp]
theorem tensorLeft_obj (s t : B) : (tensorLeft s).obj t = s ⊠ t := (rfl)

@[simp]
theorem tensorLeft_map (s : B) {t t' : B} (g : t ⟶ t') :
    (tensorLeft s).map g = tensorLeftMap s g := (rfl)

@[simp]
theorem tensorLeft_map₂ (s : B) {t t' : B} {g g' : t ⟶ t'} (η : g ⟶ g') :
    (tensorLeft s).map₂ η = tensorLeftMap₂ s η := (rfl)

@[simp]
theorem tensorRight_obj (s t : B) : (tensorRight t).obj s = s ⊠ t := (rfl)

@[simp]
theorem tensorRight_map {s s' : B} (f : s ⟶ s') (t : B) :
    (tensorRight t).map f = tensorRightMap f t := (rfl)

@[simp]
theorem tensorRight_map₂ {s s' : B} {f f' : s ⟶ s'} (η : f ⟶ f') (t : B) :
    (tensorRight t).map₂ η = tensorRightMap₂ η t := (rfl)

/-- Left tensoring by the unit is the identity 2-functor. -/
theorem tensorLeft_tensorUnit : tensorLeft (tensorUnit : B) = StrictPseudofunctor.id B :=
  StrictPseudofunctor.hext tensorUnit_tensorObj tensorLeftMap_tensorUnit
    tensorLeftMap₂_tensorUnit

/-- Right tensoring by the unit is the identity 2-functor. -/
theorem tensorRight_tensorUnit : tensorRight (tensorUnit : B) = StrictPseudofunctor.id B :=
  StrictPseudofunctor.hext tensorObj_tensorUnit tensorRightMap_tensorUnit
    tensorRightMap₂_tensorUnit

/-- Left tensoring by `s ⊠ t` is left tensoring by `t` followed by left tensoring by `s`. -/
theorem tensorLeft_tensorObj (s t : B) :
    tensorLeft (s ⊠ t) = (tensorLeft t).comp (tensorLeft s) :=
  StrictPseudofunctor.hext (tensorObj_assoc s t) (tensorLeftMap_tensorObj s t)
    (tensorLeftMap₂_tensorObj s t)

/-- Right tensoring by `s ⊠ t` is right tensoring by `s` followed by right tensoring by `t`. -/
theorem tensorRight_tensorObj (s t : B) :
    tensorRight (s ⊠ t) = (tensorRight s).comp (tensorRight t) :=
  StrictPseudofunctor.hext (fun u ↦ (tensorObj_assoc u s t).symm)
    (fun f ↦ tensorRightMap_tensorObj f s t) (fun η ↦ tensorRightMap₂_tensorObj η s t)

/-- Left and right tensoring by objects commute: `s ⊠ (- ⊠ u) = (s ⊠ -) ⊠ u`. -/
theorem tensorRight_comp_tensorLeft (s u : B) :
    (tensorRight u).comp (tensorLeft s) = (tensorLeft s).comp (tensorRight u) :=
  StrictPseudofunctor.hext (fun t ↦ (tensorObj_assoc s t u).symm)
    (fun g ↦ tensorLeftMap_tensorRightMap s g u) (fun η ↦ tensorLeftMap₂_tensorRightMap₂ s η u)

/-- Heterogeneous congruence for left tensoring. -/
theorem tensorLeftMap_congr_heq {a A s t S T : B} (ha : a = A) (hs : s = S) (ht : t = T)
    {f : s ⟶ t} {f' : S ⟶ T} (hf : f ≍ f') :
    tensorLeftMap a f ≍ tensorLeftMap A f' := by
  subst ha hs ht
  obtain rfl := eq_of_heq hf
  rfl

/-- Heterogeneous congruence for right tensoring. -/
theorem tensorRightMap_congr_heq {s t S T b B' : B} (hs : s = S) (ht : t = T) (hb : b = B')
    {f : s ⟶ t} {f' : S ⟶ T} (hf : f ≍ f') :
    tensorRightMap f b ≍ tensorRightMap f' B' := by
  subst hs ht hb
  obtain rfl := eq_of_heq hf
  rfl

/-- Heterogeneous congruence for left tensoring of 2-morphisms. -/
theorem tensorLeftMap₂_congr_heq {a A s t S T : B} (ha : a = A) (hs : s = S) (ht : t = T)
    {f g : s ⟶ t} {f' g' : S ⟶ T} (hf : f ≍ f') (hg : g ≍ g')
    {α : f ⟶ g} {α' : f' ⟶ g'} (hα : α ≍ α') :
    tensorLeftMap₂ a α ≍ tensorLeftMap₂ A α' := by
  subst ha hs ht
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hα
  rfl

/-- Heterogeneous congruence for right tensoring of 2-morphisms. -/
theorem tensorRightMap₂_congr_heq {s t S T b B' : B} (hs : s = S) (ht : t = T) (hb : b = B')
    {f g : s ⟶ t} {f' g' : S ⟶ T} (hf : f ≍ f') (hg : g ≍ g')
    {α : f ⟶ g} {α' : f' ⟶ g'} (hα : α ≍ α') :
    tensorRightMap₂ α b ≍ tensorRightMap₂ α' B' := by
  subst hs ht hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hα
  rfl

/-- Heterogeneous congruence for tensorator homs. -/
theorem tensorator_hom_congr_heq {s t s' t' S T S' T' : B}
    (hs : s = S) (ht : t = T) (hs' : s' = S') (ht' : t' = T')
    {f : s ⟶ t} {f' : S ⟶ T} {g : s' ⟶ t'} {g' : S' ⟶ T'} (hf : f ≍ f') (hg : g ≍ g') :
    (tensorator f g).hom ≍ (tensorator f' g').hom := by
  subst hs ht hs' ht'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

section Tensorator

variable {s t s' t' : B}

/-- Naturality of the inverse tensorator in its first 1-morphism. -/
@[reassoc]
theorem tensorator_inv_naturality_left {f f' : s ⟶ t} (η : f ⟶ f') (g : s' ⟶ t') :
    (tensorator f g).inv ≫ tensorLeftMap s g ◁ tensorRightMap₂ η t' =
      tensorRightMap₂ η s' ▷ tensorLeftMap t g ≫ (tensorator f' g).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact tensorator_hom_naturality_left η g

/-- Naturality of the inverse tensorator in its second 1-morphism. -/
@[reassoc]
theorem tensorator_inv_naturality_right (f : s ⟶ t) {g g' : s' ⟶ t'} (θ : g ⟶ g') :
    (tensorator f g).inv ≫ tensorLeftMap₂ s θ ▷ tensorRightMap f t' =
      tensorRightMap f s' ◁ tensorLeftMap₂ t θ ≫ (tensorator f g').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact tensorator_hom_naturality_right f θ

/-- The inverse tensorator of a composite in its first variable. -/
theorem tensorator_inv_comp_left {u : B} (f₁ : s ⟶ t) (f₂ : t ⟶ u) (g : s' ⟶ t') :
    (tensorator (f₁ ≫ f₂) g).inv =
      eqToHom (tensorRightMap_comp f₁ f₂ s') ▷ tensorLeftMap u g ≫
        (α_ _ _ _).hom ≫ tensorRightMap f₁ s' ◁ (tensorator f₂ g).inv ≫ (α_ _ _ _).inv ≫
          (tensorator f₁ g).inv ▷ tensorRightMap f₂ t' ≫ (α_ _ _ _).hom ≫
            tensorLeftMap s g ◁ eqToHom (tensorRightMap_comp f₁ f₂ t').symm := by
  apply Iso.inv_ext
  rw [tensorator_hom_comp_left]
  simp [Category.assoc]

/-- The inverse tensorator of a composite in its second variable. -/
theorem tensorator_inv_comp_right {u' : B} (f : s ⟶ t) (g₁ : s' ⟶ t') (g₂ : t' ⟶ u') :
    (tensorator f (g₁ ≫ g₂)).inv =
      tensorRightMap f s' ◁ eqToHom (tensorLeftMap_comp t g₁ g₂) ≫
        (α_ _ _ _).inv ≫ (tensorator f g₁).inv ▷ tensorLeftMap t g₂ ≫ (α_ _ _ _).hom ≫
          tensorLeftMap s g₁ ◁ (tensorator f g₂).inv ≫ (α_ _ _ _).inv ≫
            eqToHom (tensorLeftMap_comp s g₁ g₂).symm ▷ tensorRightMap f u' := by
  apply Iso.inv_ext
  rw [tensorator_hom_comp_right]
  simp [Category.assoc]

/-- The forward tensorator of a composite in its first variable, up to boundary transports.
The middle associator connects the two elementary crossings. -/
theorem tensorator_hom_comp_left_heq {u : B} (f₁ : s ⟶ t) (f₂ : t ⟶ u)
    (g : s' ⟶ t') :
    (tensorator (f₁ ≫ f₂) g).hom ≍
      (tensorator f₁ g).hom ▷ tensorRightMap f₂ t' ≫
        (α_ (tensorRightMap f₁ s') (tensorLeftMap t g) (tensorRightMap f₂ t')).hom ≫
          tensorRightMap f₁ s' ◁ (tensorator f₂ g).hom := by
  rw [tensorator_hom_comp_left]
  rw [Strict.associator_eqToIso (tensorLeftMap s g)
      (tensorRightMap f₁ t') (tensorRightMap f₂ t'),
    Strict.associator_eqToIso (tensorRightMap f₁ s')
      (tensorRightMap f₂ s') (tensorLeftMap u g)]
  simp only [eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff]
  simp only [← Category.assoc, comp_eqToHom_heq_iff]
  rfl

/-- The forward tensorator of a composite in its second variable, up to boundary transports.
The middle inverse associator remains explicit between the two elementary crossings. -/
theorem tensorator_hom_comp_right_heq {u' : B} (f : s ⟶ t)
    (g₁ : s' ⟶ t') (g₂ : t' ⟶ u') :
    (tensorator f (g₁ ≫ g₂)).hom ≍
      tensorLeftMap s g₁ ◁ (tensorator f g₂).hom ≫
        (α_ (tensorLeftMap s g₁) (tensorRightMap f t') (tensorLeftMap t g₂)).inv ≫
          (tensorator f g₁).hom ▷ tensorLeftMap t g₂ := by
  rw [tensorator_hom_comp_right]
  rw [Strict.associator_eqToIso (tensorLeftMap s g₁)
      (tensorLeftMap s g₂) (tensorRightMap f u'),
    Strict.associator_eqToIso (tensorRightMap f s')
      (tensorLeftMap t g₁) (tensorLeftMap t g₂)]
  simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff]
  simp only [← Category.assoc, comp_eqToHom_heq_iff]
  rfl

/-- The inverse tensorator of a composite in its first variable, up to boundary transports.
The middle inverse associator connects the two inverse crossings. -/
theorem tensorator_inv_comp_left_heq {u : B} (f₁ : s ⟶ t) (f₂ : t ⟶ u)
    (g : s' ⟶ t') :
    (tensorator (f₁ ≫ f₂) g).inv ≍
      tensorRightMap f₁ s' ◁ (tensorator f₂ g).inv ≫
        (α_ (tensorRightMap f₁ s') (tensorLeftMap t g) (tensorRightMap f₂ t')).inv ≫
          (tensorator f₁ g).inv ▷ tensorRightMap f₂ t' := by
  rw [tensorator_inv_comp_left]
  rw [Strict.associator_eqToIso (tensorRightMap f₁ s')
      (tensorRightMap f₂ s') (tensorLeftMap u g),
    Strict.associator_eqToIso (tensorLeftMap s g)
      (tensorRightMap f₁ t') (tensorRightMap f₂ t')]
  simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff]
  simp only [← Category.assoc, comp_eqToHom_heq_iff]
  rfl

/-- The inverse tensorator of a composite in its second variable, up to boundary transports.
The middle associator remains explicit between the two inverse crossings. -/
theorem tensorator_inv_comp_right_heq {u' : B} (f : s ⟶ t)
    (g₁ : s' ⟶ t') (g₂ : t' ⟶ u') :
    (tensorator f (g₁ ≫ g₂)).inv ≍
      (tensorator f g₁).inv ▷ tensorLeftMap t g₂ ≫
        (α_ (tensorLeftMap s g₁) (tensorRightMap f t') (tensorLeftMap t g₂)).hom ≫
          tensorLeftMap s g₁ ◁ (tensorator f g₂).inv := by
  rw [tensorator_inv_comp_right]
  rw [Strict.associator_eqToIso (tensorRightMap f s')
      (tensorLeftMap t g₁) (tensorLeftMap t g₂),
    Strict.associator_eqToIso (tensorLeftMap s g₁)
      (tensorLeftMap s g₂) (tensorRightMap f u')]
  simp only [eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_comp_heq_iff]
  simp only [← Category.assoc, comp_eqToHom_heq_iff]
  rfl

/-- The tensorator depends on its first 1-morphism only through its equality class. -/
theorem tensorator_hom_congr_left {f f' : s ⟶ t} (h : f = f') (g : s' ⟶ t') :
    (tensorator f g).hom =
      eqToHom (by rw [h]) ≫ (tensorator f' g).hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The tensorator depends on its second 1-morphism only through its equality class. -/
theorem tensorator_hom_congr_right (f : s ⟶ t) {g g' : s' ⟶ t'} (h : g = g') :
    (tensorator f g).hom =
      eqToHom (by rw [h]) ≫ (tensorator f g').hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The tensorator of an identity with any 1-morphism is the identity, up to the strict unit
laws identifying its source and target. -/
@[simp]
theorem tensorator_hom_id_left (s : B) (g : s' ⟶ t') :
    (tensorator (𝟙 s) g).hom = eqToHom (by
      rw [tensorRightMap_id, tensorRightMap_id, Strict.comp_id, Strict.id_comp]) := by
  -- The composition law gives idempotence up to transport; cancel_epi cancels the tensorator.
  have key := tensorator_hom_comp_left (𝟙 s) (𝟙 s) g
  rw [tensorator_hom_congr_left (Strict.id_comp (𝟙 s)),
    whiskerRight_congr (tensorRightMap_id s t'), congr_whiskerLeft (tensorRightMap_id s s')] at key
  simp [Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
    Strict.leftUnitor_eqToIso, Category.assoc] at key
  simpa only [cancel_epi, eqToHom_comp_iff, comp_eqToHom_iff, eqToHom_trans] using key.symm

/-- The tensorator of any 1-morphism with an identity is the identity, up to the strict unit
laws identifying its source and target. -/
@[simp]
theorem tensorator_hom_id_right (f : s ⟶ t) (s' : B) :
    (tensorator f (𝟙 s')).hom = eqToHom (by
      rw [tensorLeftMap_id, tensorLeftMap_id, Strict.comp_id, Strict.id_comp]) := by
  -- The composition law gives idempotence up to transport; cancel_epi cancels the tensorator.
  have key := tensorator_hom_comp_right f (𝟙 s') (𝟙 s')
  rw [tensorator_hom_congr_right f (Strict.id_comp (𝟙 s')),
    congr_whiskerLeft (tensorLeftMap_id s s'), whiskerRight_congr (tensorLeftMap_id t s')] at key
  -- Keep the transports: iso naturality would undo tensorator_hom_congr_right.
  simp [Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
    Strict.leftUnitor_eqToIso, Category.assoc, -eqToHom_iso_hom_naturality] at key
  simpa only [cancel_epi, eqToHom_comp_iff, comp_eqToHom_iff, eqToHom_trans] using key.symm

@[simp]
theorem tensorator_inv_id_left (s : B) (g : s' ⟶ t') :
    (tensorator (𝟙 s) g).inv = eqToHom (by
      rw [tensorRightMap_id, tensorRightMap_id, Strict.comp_id, Strict.id_comp]) :=
  Iso.inv_ext (by simp)

@[simp]
theorem tensorator_inv_id_right (f : s ⟶ t) (s' : B) :
    (tensorator f (𝟙 s')).inv = eqToHom (by
      rw [tensorLeftMap_id, tensorLeftMap_id, Strict.comp_id, Strict.id_comp]) :=
  Iso.inv_ext (by simp)

/-- The source of `tensorator (tensorLeftMap a f) g` is the image under left tensoring by `a`
of the source of `tensorator f g`. -/
theorem tensorator_tensorLeftMap_source_heq (a : B) {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    tensorLeftMap (a ⊠ s) g ≫ tensorRightMap (tensorLeftMap a f) t' ≍
      tensorLeftMap a (tensorLeftMap s g ≫ tensorRightMap f t') := by
  rw [tensorLeftMap_comp]
  exact heq_comp (tensorObj_assoc a s s') (tensorObj_assoc a s t') (tensorObj_assoc a t t')
    (tensorLeftMap_tensorObj a s g) (tensorLeftMap_tensorRightMap a f t').symm

/-- The target of `tensorator (tensorLeftMap a f) g` is the image under left tensoring by `a`
of the target of `tensorator f g`. -/
theorem tensorator_tensorLeftMap_target_heq (a : B) {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    tensorRightMap (tensorLeftMap a f) s' ≫ tensorLeftMap (a ⊠ t) g ≍
      tensorLeftMap a (tensorRightMap f s' ≫ tensorLeftMap t g) := by
  rw [tensorLeftMap_comp]
  exact heq_comp (tensorObj_assoc a s s') (tensorObj_assoc a t s') (tensorObj_assoc a t t')
    (tensorLeftMap_tensorRightMap a f s').symm (tensorLeftMap_tensorObj a t g)

/-- The sources of `tensorator (tensorRightMap f b) g` and `tensorator f (tensorLeftMap b g)`
agree. -/
theorem tensorator_tensorRightMap_left_source_heq {s t : B} (f : s ⟶ t) (b : B) {s' t' : B}
    (g : s' ⟶ t') :
    tensorLeftMap (s ⊠ b) g ≫ tensorRightMap (tensorRightMap f b) t' ≍
      tensorLeftMap s (tensorLeftMap b g) ≫ tensorRightMap f (b ⊠ t') :=
  heq_comp (tensorObj_assoc s b s') (tensorObj_assoc s b t') (tensorObj_assoc t b t')
    (tensorLeftMap_tensorObj s b g) (tensorRightMap_tensorObj f b t').symm

/-- The targets of `tensorator (tensorRightMap f b) g` and `tensorator f (tensorLeftMap b g)`
agree. -/
theorem tensorator_tensorRightMap_left_target_heq {s t : B} (f : s ⟶ t) (b : B) {s' t' : B}
    (g : s' ⟶ t') :
    tensorRightMap (tensorRightMap f b) s' ≫ tensorLeftMap (t ⊠ b) g ≍
      tensorRightMap f (b ⊠ s') ≫ tensorLeftMap t (tensorLeftMap b g) :=
  heq_comp (tensorObj_assoc s b s') (tensorObj_assoc t b s') (tensorObj_assoc t b t')
    (tensorRightMap_tensorObj f b s').symm (tensorLeftMap_tensorObj t b g)

/-- The source of `tensorator f (tensorRightMap g b)` is the image under right tensoring by `b`
of the source of `tensorator f g`. -/
theorem tensorator_tensorRightMap_right_source_heq {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t')
    (b : B) :
    tensorLeftMap s (tensorRightMap g b) ≫ tensorRightMap f (t' ⊠ b) ≍
      tensorRightMap (tensorLeftMap s g ≫ tensorRightMap f t') b := by
  rw [tensorRightMap_comp]
  exact heq_comp (tensorObj_assoc s s' b).symm (tensorObj_assoc s t' b).symm
    (tensorObj_assoc t t' b).symm (tensorLeftMap_tensorRightMap s g b)
    (tensorRightMap_tensorObj f t' b)

/-- The target of `tensorator f (tensorRightMap g b)` is the image under right tensoring by `b`
of the target of `tensorator f g`. -/
theorem tensorator_tensorRightMap_right_target_heq {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t')
    (b : B) :
    tensorRightMap f (s' ⊠ b) ≫ tensorLeftMap t (tensorRightMap g b) ≍
      tensorRightMap (tensorRightMap f s' ≫ tensorLeftMap t g) b := by
  rw [tensorRightMap_comp]
  exact heq_comp (tensorObj_assoc s s' b).symm (tensorObj_assoc t s' b).symm
    (tensorObj_assoc t t' b).symm (tensorRightMap_tensorObj f s' b)
    (tensorLeftMap_tensorRightMap t g b)

/-- Left tensoring is compatible with the inverse tensorator. -/
theorem tensorator_inv_tensorLeftMap (a : B) {s t s' t' : B}
    (f : s ⟶ t) (g : s' ⟶ t') :
    (tensorator (tensorLeftMap a f) g).inv ≍ tensorLeftMap₂ a (tensorator f g).inv := by
  apply Iso.inv_heq_of_hom_heq (D := fun p : B × B => p.1 ⟶ p.2)
    (i := ((a ⊠ s) ⊠ s', (a ⊠ t) ⊠ t'))
    (j := (a ⊠ (s ⊠ s'), a ⊠ (t ⊠ t')))
    (tensorator (tensorLeftMap a f) g) ((tensorLeft a).map₂Iso (tensorator f g))
    (Prod.ext (tensorObj_assoc a s s') (tensorObj_assoc a t t'))
  · exact tensorator_tensorLeftMap_source_heq a f g
  · exact tensorator_tensorLeftMap_target_heq a f g
  · exact tensorator_hom_tensorLeftMap a f g

/-- Moving an object between the two tensorator variables also preserves its inverse. -/
theorem tensorator_inv_tensorRightMap_left {s t : B} (f : s ⟶ t) (b : B)
    {s' t' : B} (g : s' ⟶ t') :
    (tensorator (tensorRightMap f b) g).inv ≍ (tensorator f (tensorLeftMap b g)).inv := by
  apply Iso.inv_heq_of_hom_heq (D := fun p : B × B => p.1 ⟶ p.2)
    (i := ((s ⊠ b) ⊠ s', (t ⊠ b) ⊠ t'))
    (j := (s ⊠ (b ⊠ s'), t ⊠ (b ⊠ t')))
    (tensorator (tensorRightMap f b) g) (tensorator f (tensorLeftMap b g))
    (Prod.ext (tensorObj_assoc s b s') (tensorObj_assoc t b t'))
  · exact tensorator_tensorRightMap_left_source_heq f b g
  · exact tensorator_tensorRightMap_left_target_heq f b g
  · exact tensorator_hom_tensorRightMap_left f b g

/-- Right tensoring is compatible with the inverse tensorator. -/
theorem tensorator_inv_tensorRightMap_right {s t s' t' : B}
    (f : s ⟶ t) (g : s' ⟶ t') (b : B) :
    (tensorator f (tensorRightMap g b)).inv ≍ tensorRightMap₂ (tensorator f g).inv b := by
  apply Iso.inv_heq_of_hom_heq (D := fun p : B × B => p.1 ⟶ p.2)
    (i := (s ⊠ (s' ⊠ b), t ⊠ (t' ⊠ b)))
    (j := ((s ⊠ s') ⊠ b, (t ⊠ t') ⊠ b))
    (tensorator f (tensorRightMap g b)) ((tensorRight b).map₂Iso (tensorator f g))
    (Prod.ext (tensorObj_assoc s s' b).symm (tensorObj_assoc t t' b).symm)
  · exact tensorator_tensorRightMap_right_source_heq f g b
  · exact tensorator_tensorRightMap_right_target_heq f g b
  · exact tensorator_hom_tensorRightMap_right f g b

end Tensorator

end SemistrictMonoidal

end TauCeti
