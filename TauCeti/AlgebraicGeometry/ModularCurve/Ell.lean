/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
public import TauCeti.AlgebraicGeometry.Limits.Affine.Product
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GeometricJ

/-!
# The category `Ell/B` of elliptic curves over `B`-schemes

Let `B` be a scheme. The category `Ell/B` of Katz and Mazur has as objects the pairs `(S, E)` of a
`B`-scheme `S` and an elliptic curve `E` over `S` (`EllipticCurveGeom S`), and as arrows
`(S', E') ⟶ (S, E)` the pairs of a morphism of `B`-schemes `f : S' ⟶ S` and a morphism
`g : E' ⟶ E` carrying the zero section of `E'` to that of `E`, such that the square formed by
`g`, `f` and the two structure morphisms is cartesian. Thus every arrow exhibits its source as a
base change of its target. For a ring `R`, the category `Ell/R` of Katz and Mazur is `Ell/Spec R`.
A moduli problem is a contravariant functor on this category.

The forgetful functor `EllObj.forget B : Ell/B ⥤ Sch/B`, sending `(S, E)` to `S`, makes `Ell/B` a
category fibred in groupoids over `Sch/B`:

* every arrow of `Ell/B` is strongly cartesian (`EllObj.isStronglyCartesian`): an arrow
  `X ⟶ Z` factors through an arrow `Y ⟶ Z` along any compatible morphism of bases, uniquely
  (`EllObj.Hom.lift` and `EllObj.Hom.eq_lift`), because the square of `Y ⟶ Z` is cartesian;
* every morphism `T ⟶ S` of `B`-schemes has a lift with target `(S, E)`, namely the base change of
  `E` to `T` (`EllObj.baseChangeHom`), so `EllObj.forget B` is a fibered category;
* consequently an arrow of `Ell/B` is an isomorphism exactly when its morphism of bases is
  (`EllObj.isIso_iff_isIso_base`), and the fibre of `Ell/B` over a `B`-scheme `S` is the groupoid
  of elliptic curves over `S`.

Base change of a fixed object `X = (S, E)` is functorial in the scheme over `S`
(`EllObj.baseChangeFunctor`), with the canonical morphisms `EllipticCurveGeom.baseChangeMap`
between base changes as the morphisms of total spaces, and with the projections
`EllObj.baseChangeFunctorHom` to `X`. Along an arrow `f : X ⟶ Y` of `Ell/B`, base change of `X` is
base change of `Y` along the composite with `f.base` (`EllObj.baseChangeFunctorIso`); this is what
makes the fibres of moduli problems over `Ell/B` compatible with base change.

The `T`-points of the base change `E_T` of `X = (S, E)` to a scheme `T` over `S` are the points of
`E` with values in `T` (`EllObj.baseChangePointsEquiv`), naturally in `T`
(`EllObj.baseChangePointsEquiv_pointsPullback`).

An arrow of `Ell/B` is determined by its morphism of total spaces (`EllObj.hom_ext`): the morphism
of bases is recovered through the zero section (`EllObj.Hom.base_eq`). It is automatically
compatible with the group laws (`EllObj.Hom.addition_total` and `EllObj.Hom.neg_total`).

## Main definitions

* `TauCeti.AlgebraicGeometry.EllObj B`: the objects of `Ell/B`.
* `TauCeti.AlgebraicGeometry.EllObj.Hom X Y`: the arrows of `Ell/B`, cartesian pointed morphisms
  of elliptic curves over morphisms of `B`-schemes, with the category structure `EllObj.category`.
* `TauCeti.AlgebraicGeometry.EllObj.homOfPointedIso`: the arrow over the identity induced by
  a pointed isomorphism of curves over the same base.
* `TauCeti.AlgebraicGeometry.EllObj.forget B`: the functor `Ell/B ⥤ Over B` to the base.
* `TauCeti.AlgebraicGeometry.EllObj.baseChange` and
  `TauCeti.AlgebraicGeometry.EllObj.baseChangeHom`: the base change of an object along a morphism
  of `B`-schemes, with its arrow to the object.
* `TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctor X`: base change of an object `X = (S, E)`
  of `Ell/B` as a functor from schemes over `S` to `Ell/B`.
* `TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctorIso f`: for an arrow `f : X ⟶ Y`, the natural
  isomorphism between base change of `X` and base change of `Y` along the composite with `f.base`.
* `TauCeti.AlgebraicGeometry.EllObj.negIso`: the automorphism of `(E/S)` over the identity of `S`
  given by the negation of `E`.
* `TauCeti.AlgebraicGeometry.EllObj.isoOfPointedIso`: the isomorphism of `Ell/B` over the identity
  of `S` given by a pointed isomorphism of elliptic curves over `S`.
* `TauCeti.AlgebraicGeometry.EllObj.isoBaseChange g`: for an arrow `g : X ⟶ Y`, the isomorphism of
  `X` with the base change of `Y` along `g.base`.
* `TauCeti.AlgebraicGeometry.EllObj.baseChangePointsEquiv X T`: the `T`-points of the base change
  of `X = (S, E)` to `T` are the points of `E` with values in `T`.
* `TauCeti.AlgebraicGeometry.EllObj.prodCurve B C`: an elliptic curve `C` over a scheme `M`, pulled
  back to `B × M`, as an object of `Ell/B`; `prodCurvePoint B R` is the pullback of a point `R`
  of `C`.
* `TauCeti.AlgebraicGeometry.EllObj.homProdCurveEquiv X`: arrows `X ⟶ prodCurve B C` are the
  cartesian morphisms from the curve of `X` to `C` preserving the zero sections.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.isStronglyCartesian`: every arrow of `Ell/B` is strongly
  cartesian over `Sch/B`.
* `TauCeti.AlgebraicGeometry.EllObj.isFibered_forget`: `Ell/B` is a fibered category over `Sch/B`.
* `TauCeti.AlgebraicGeometry.EllObj.isIso_iff_isIso_base`: an arrow of `Ell/B` is an isomorphism
  if and only if its morphism of bases is.
* `TauCeti.AlgebraicGeometry.EllObj.exists_isPullback_base`: two arrows of `Ell/B` with the same
  target complete to a commutative square whose square of bases is cartesian.
* `TauCeti.AlgebraicGeometry.EllObj.exists_isPullback_total`: two arrows of `Ell/B` with the same
  target complete to a commutative square whose square of total spaces is cartesian.
* `TauCeti.AlgebraicGeometry.EllObj.hom_eq_id_or_eq_negIso_hom`: over a field, an elliptic curve
  with `j ≠ 0, 1728` has no endomorphisms in `Ell/B` over the identity of the base besides `±1`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4.
* The Stacks Project, *Categories*, Section *Fibred categories* (Tag 02XJ) and Section
  *Categories fibred in groupoids* (Tag 003S).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- An **object of `Ell/B`**: a scheme `base` over `B`, through `structureMap`, together with an
elliptic curve `curve` over `base`. For a ring `R`, the objects of the category `Ell/R` of Katz and
Mazur are the objects of `EllObj (Spec R)`. -/
structure EllObj (B : Scheme.{u}) where
  /-- The base scheme `S` of the elliptic curve. -/
  base : Scheme.{u}
  /-- The structure morphism `S ⟶ B` of the base. -/
  structureMap : base ⟶ B
  /-- The elliptic curve over `S`. -/
  curve : EllipticCurveGeom base

namespace EllObj

variable {B : Scheme.{u}}

/-- An **arrow of `Ell/B`** from `X = (S', E')` to `Y = (S, E)`: a morphism of `B`-schemes
`base : S' ⟶ S` and a morphism `total : E' ⟶ E` of total spaces such that the square formed by
`total`, `base` and the two structure morphisms is cartesian, and carrying the zero section of `E'`
to that of `E`. It exhibits `E'` as the base change of `E` along `base`. -/
structure Hom (X Y : EllObj B) where
  /-- The morphism of bases. -/
  base : X.base ⟶ Y.base
  /-- The morphism of bases is a morphism of `B`-schemes. -/
  base_structureMap : base ≫ Y.structureMap = X.structureMap
  /-- The morphism of total spaces. -/
  total : X.curve.carrier ⟶ Y.curve.carrier
  /-- The square formed by `total`, `base` and the structure morphisms is cartesian. -/
  isPullback : IsPullback total X.curve.structureMap Y.curve.structureMap base
  /-- The morphism of total spaces carries the zero section to the zero section. -/
  zero_total : X.curve.zero ≫ total = base ≫ Y.curve.zero

attribute [reassoc (attr := simp)] Hom.base_structureMap Hom.zero_total

namespace Hom

variable {X Y Z : EllObj B}

/-- The morphism of total spaces of an arrow of `Ell/B` lies over its morphism of bases. -/
@[reassoc (attr := simp)]
theorem total_structureMap (f : Hom X Y) :
    f.total ≫ Y.curve.structureMap = X.curve.structureMap ≫ f.base :=
  f.isPullback.w

/-- The morphism of total spaces of an arrow of `Ell/B` carries the addition morphism of its
source to that of its target. -/
@[reassoc]
theorem addition_total (f : Hom X Y) :
    X.curve.addition ≫ f.total = pullback.map _ _ _ _ f.total f.total f.base
      f.isPullback.w.symm f.isPullback.w.symm ≫ Y.curve.addition :=
  EllipticCurveGeom.addition_comp_of_isPullback f.isPullback f.zero_total

/-- The morphism of total spaces of an arrow of `Ell/B` carries the negation morphism of its
source to that of its target. -/
@[reassoc]
theorem neg_total (f : Hom X Y) : X.curve.neg ≫ f.total = f.total ≫ Y.curve.neg :=
  EllipticCurveGeom.neg_comp_of_isPullback f.isPullback f.zero_total

/-- The morphism of bases of an arrow of `Ell/B` is determined by its morphism of total spaces:
it is the composite of the zero section, the morphism of total spaces and the structure
morphism. -/
theorem base_eq (f : Hom X Y) : f.base = X.curve.zero ≫ f.total ≫ Y.curve.structureMap := by
  simp

/-- Two arrows of `Ell/B` with the same morphism of total spaces are equal. -/
private theorem ext_total {f g : Hom X Y} (h : f.total = g.total) : f = g := by
  have hb : f.base = g.base := by rw [f.base_eq, g.base_eq, h]
  cases f
  cases g
  simp_all

end Hom

/-- The category `Ell/B`, whose arrows are the cartesian pointed morphisms `EllObj.Hom`. The
composite of two arrows pastes their cartesian squares. -/
instance category : Category.{u} (EllObj B) where
  Hom := Hom
  id X :=
    { base := 𝟙 X.base
      base_structureMap := Category.id_comp _
      total := 𝟙 X.curve.carrier
      isPullback := IsPullback.of_horiz_isIso ⟨by simp⟩
      zero_total := by simp }
  comp f g :=
    { base := f.base ≫ g.base
      base_structureMap := by simp
      total := f.total ≫ g.total
      isPullback := f.isPullback.paste_horiz g.isPullback
      zero_total := by simp }
  -- the private `Hom.ext_total` is only visible from tactic proofs here
  id_comp f := by exact Hom.ext_total (Category.id_comp f.total)
  comp_id f := by exact Hom.ext_total (Category.comp_id f.total)
  assoc f g h := by exact Hom.ext_total (Category.assoc f.total g.total h.total)

variable {X Y Z : EllObj B}

/-- **Extensionality for arrows of `Ell/B`**: two arrows with the same morphism of total spaces
are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.total = g.total) : f = g :=
  Hom.ext_total h

@[simp]
theorem id_base (X : EllObj B) : Hom.base (𝟙 X) = 𝟙 X.base :=
  (rfl)

@[simp]
theorem id_total (X : EllObj B) : Hom.total (𝟙 X) = 𝟙 X.curve.carrier :=
  (rfl)

@[simp]
theorem comp_base (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).base = f.base ≫ g.base :=
  (rfl)

@[simp]
theorem comp_total (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).total = f.total ≫ g.total :=
  (rfl)

/-- A pointed isomorphism of elliptic curves over the same `B`-scheme gives an arrow
of `Ell/B` over the identity of that scheme. -/
def homOfPointedIso {S : Scheme.{u}} (s : S ⟶ B) {E F : EllipticCurveGeom S}
    (e : E.carrier ≅ F.carrier) (he : e.hom ≫ F.structureMap = E.structureMap)
    (h0 : E.zero ≫ e.hom = F.zero) : (⟨S, s, E⟩ : EllObj B) ⟶ ⟨S, s, F⟩ where
  base := 𝟙 S
  base_structureMap := Category.id_comp s
  total := e.hom
  isPullback := .of_horiz_isIso ⟨by simpa using he⟩
  zero_total := by simpa using h0

section

variable {S : Scheme.{u}} (s : S ⟶ B) {E F : EllipticCurveGeom S}
  (e : E.carrier ≅ F.carrier) (he : e.hom ≫ F.structureMap = E.structureMap)
  (h0 : E.zero ≫ e.hom = F.zero)

@[simp]
theorem homOfPointedIso_base : (homOfPointedIso s e he h0).base = 𝟙 S :=
  (rfl)

@[simp]
theorem homOfPointedIso_total : (homOfPointedIso s e he h0).total = e.hom :=
  (rfl)

end

/-- The base of an object of `Ell/B` is a scheme over `B`, through its structure morphism. -/
instance overBase (X : EllObj B) : X.base.Over B := ⟨X.structureMap⟩

/-- The structure morphism of the base of an object of `Ell/B`. -/
@[simp]
theorem base_over (X : EllObj B) : X.base ↘ B = X.structureMap :=
  (rfl)

/-- The morphism of bases of an arrow of `Ell/B` is a morphism of schemes over `B`. -/
instance isOver_base (f : X ⟶ Y) : f.base.IsOver B := ⟨f.base_structureMap⟩

/-! ### The cartesian factorisation -/

namespace Hom

/-- **The cartesian factorisation in `Ell/B`.** Given arrows `g : Y ⟶ Z` and `f : X ⟶ Z` and a
morphism of bases `h : X.base ⟶ Y.base` with `h ≫ g.base = f.base`, this is the arrow `X ⟶ Y`
over `h` whose composite with `g` is `f` (`Hom.lift_comp`). It is unique (`Hom.eq_lift`). Its
morphism of total spaces is `EllipticCurveGeom.baseChangeLift`, induced by the cartesian square
of `g`. -/
noncomputable def lift (g : Y ⟶ Z) (f : X ⟶ Z) (h : X.base ⟶ Y.base) (hh : h ≫ g.base = f.base) :
    X ⟶ Y where
  base := h
  base_structureMap := by rw [← g.base_structureMap, reassoc_of% hh, f.base_structureMap]
  total := EllipticCurveGeom.baseChangeLift g.isPullback f.isPullback.toCommSq hh
  isPullback := EllipticCurveGeom.isPullback_baseChangeLift g.isPullback f.isPullback hh
  zero_total := EllipticCurveGeom.zero_baseChangeLift g.isPullback f.isPullback.toCommSq hh
    g.zero_total f.zero_total

variable (g : Y ⟶ Z) (f : X ⟶ Z) (h : X.base ⟶ Y.base) (hh : h ≫ g.base = f.base)

@[simp]
theorem lift_base : (lift g f h hh).base = h :=
  (rfl)

@[reassoc (attr := simp)]
theorem lift_total_total : (lift g f h hh).total ≫ g.total = f.total :=
  EllipticCurveGeom.baseChangeLift_fst _ _ _

/-- The cartesian factorisation `Hom.lift g f h hh` composed with `g` is `f`. -/
@[reassoc (attr := simp)]
theorem lift_comp : lift g f h hh ≫ g = f :=
  hom_ext (lift_total_total g f h hh)

/-- **Uniqueness of the cartesian factorisation.** An arrow `k : X ⟶ Y` over `h` whose composite
with `g` is `f` is the cartesian factorisation `Hom.lift g f h hh`. -/
theorem eq_lift (k : X ⟶ Y) (hk : k ≫ g = f) (hkb : k.base = h) : k = lift g f h hh := by
  subst hk hkb
  ext
  exact g.isPullback.hom_ext (by simp) (by simp)

end Hom

/-! ### The forgetful functor to the base -/

variable (B) in
/-- The **forgetful functor** `Ell/B ⥤ Sch/B`, sending an elliptic curve `E` over a `B`-scheme `S`
to `S`, and an arrow of `Ell/B` to its morphism of bases. -/
@[expose, simps]
def forget : EllObj B ⥤ Over B where
  obj X := Over.mk X.structureMap
  map f := Over.homMk f.base f.base_structureMap

/-- An arrow of `Ell/B` lies over every morphism of `B`-schemes with the same underlying morphism
of schemes as its morphism of bases. -/
theorem isHomLift_of_base_eq {f : X ⟶ Y} {g : (forget B).obj X ⟶ (forget B).obj Y}
    (h : f.base = g.left) : (forget B).IsHomLift g f := by
  obtain rfl : (forget B).map f = g := Over.OverMorphism.ext h
  infer_instance

/-- **Every arrow of `Ell/B` is strongly cartesian** over `Sch/B`: the cartesian factorisation
`Hom.lift` is the unique lift of a morphism of bases. -/
instance isStronglyCartesian {R S : Over B} (g : R ⟶ S) (f : X ⟶ Y) [(forget B).IsHomLift g f] :
    (forget B).IsStronglyCartesian g f := by
  subst_hom_lift (forget B) g f
  refine { universal_property' := fun {X'} k φ _ ↦ ?_ }
  have hb : k.left ≫ f.base = φ.base :=
    congr_arg CommaMorphism.left (IsHomLift.eq_of_isHomLift (forget B) (k ≫ (forget B).map f) φ)
  refine ⟨Hom.lift f φ k.left hb,
    ⟨isHomLift_of_base_eq (Hom.lift_base _ _ _ _), Hom.lift_comp _ _ _ _⟩, ?_⟩
  rintro χ ⟨hχ, hχf⟩
  exact Hom.eq_lift _ _ _ _ χ hχf
    (congr_arg CommaMorphism.left (IsHomLift.eq_of_isHomLift (forget B) k χ)).symm

/-- Two arrows `X ⟶ Y` of `Ell/B` with the same morphism of bases and the same composite with an
arrow `g : Y ⟶ Z` are equal, since `g` is strongly cartesian. -/
theorem hom_ext_of_comp (g : Y ⟶ Z) {k k' : X ⟶ Y} (hk : k ≫ g = k' ≫ g)
    (hb : k.base = k'.base) : k = k' :=
  have := isHomLift_of_base_eq (f := k) (g := (forget B).map k) rfl
  have := isHomLift_of_base_eq (f := k') (g := (forget B).map k) hb.symm
  Functor.IsStronglyCartesian.ext (forget B) ((forget B).map g) g ((forget B).map k) hk

/-! ### Base change -/

/-- The **base change** of an object `X = (S, E)` of `Ell/B` along a morphism `g : T ⟶ S` of
`B`-schemes: the elliptic curve `E.baseChange g.left` over `T`. -/
@[expose, simps]
noncomputable def baseChange (X : EllObj B) {T : Over B} (g : T ⟶ (forget B).obj X) : EllObj B where
  base := T.left
  structureMap := T.hom
  curve := X.curve.baseChange g.left

/-- The arrow of `Ell/B` from the base change of `X` along `g` to `X`, lying over `g`. Its
morphism of total spaces is the first projection of the fibre product. -/
noncomputable def baseChangeHom (X : EllObj B) {T : Over B} (g : T ⟶ (forget B).obj X) :
    X.baseChange g ⟶ X where
  base := g.left
  base_structureMap := Over.w g
  total := (X.curve.baseChangeIso g.left).hom ≫ pullback.fst _ _
  isPullback := X.curve.isPullback_baseChange g.left
  zero_total := (X.curve.zero_baseChangeIso_hom_assoc g.left _).trans (pullbackSection_fst _ _ _ _)

variable (X : EllObj B) {T : Over B} (g : T ⟶ (forget B).obj X)

@[simp]
theorem baseChangeHom_base : (X.baseChangeHom g).base = g.left :=
  (rfl)

@[simp]
theorem baseChangeHom_total :
    (X.baseChangeHom g).total = (X.curve.baseChangeIso g.left).hom ≫ pullback.fst _ _ :=
  (rfl)

/-- A natural invariant of elliptic families pulls back along any map of bases over B. -/
theorem comp_invariant_baseChange {M S S' : Scheme.{u}} {s : S ⟶ B} {s' : S' ⟶ B}
    (t : ∀ X : EllObj B, X.base ⟶ M) (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (E : EllipticCurveGeom S) (f : S' ⟶ S) (hs : f ≫ s = s') :
    f ≫ t ⟨S, s, E⟩ = t ⟨S', s', E.baseChange f⟩ := by
  have h := ht ((EllObj.mk S s E).baseChangeHom (T := Over.mk s') (Over.homMk f hs))
  rw [baseChangeHom_base] at h
  -- The exposed definition of baseChange packages the pulled-back curve over Over.mk s'.
  exact h

/-- The arrow `baseChangeHom X g` lies over `g`. -/
instance isHomLift_baseChangeHom : (forget B).IsHomLift g (X.baseChangeHom g) :=
  isHomLift_of_base_eq (baseChangeHom_base X g)

/-- **`Ell/B` is fibred over `Sch/B`**: every morphism of `B`-schemes `T ⟶ S` lifts to an arrow of
`Ell/B` with target any given elliptic curve over `S`, namely the base change. Since every arrow
of `Ell/B` is cartesian, `Ell/B` is a category fibred in groupoids. -/
instance isFibered_forget : (forget B).IsFibered :=
  .of_exists_isStronglyCartesian fun X _ g ↦
    ⟨X.baseChange g, X.baseChangeHom g, inferInstance⟩

/-- The **base-change functor** of an object `X = (S, E)` of `Ell/B`: it sends a scheme `T` over
`S`, through `t : T ⟶ S`, to the elliptic curve `E.baseChange t` over the `B`-scheme `T`, and a
morphism `k : T' ⟶ T` of schemes over `S` to the arrow of `Ell/B` over `k` whose morphism of total
spaces is the canonical morphism `E.baseChangeMap k` between the base changes. -/
@[expose, simps obj_base obj_structureMap obj_curve map_base map_total]
noncomputable def baseChangeFunctor (X : EllObj B) : Over X.base ⥤ EllObj B where
  obj T := ⟨T.left, T.hom ≫ X.structureMap, X.curve.baseChange T.hom⟩
  map {T' T} k :=
    { base := k.left
      base_structureMap := by simp
      total := X.curve.baseChangeMap k.left (Over.w k)
      isPullback := .of_right (by simpa using X.curve.isPullback_baseChange T'.hom) (by simp)
        (X.curve.isPullback_baseChange T.hom)
      zero_total := X.curve.zero_baseChangeMap _ _ }
  map_id T := hom_ext (by simp)
  map_comp k l := hom_ext (by simp)

/-- **An arrow of `Ell/B` is an isomorphism if and only if its morphism of bases is.** In
particular, every arrow of `Ell/B` lying over the identity of its base is an isomorphism, so the
fibres of `Ell/B` are groupoids. -/
theorem isIso_iff_isIso_base (f : X ⟶ Y) : IsIso f ↔ IsIso f.base := by
  constructor
  -- `(Over.forget B).map ((forget B).map f)` is `f.base` by `Over.homMk_left`
  · intro
    exact Functor.map_isIso (Over.forget B) ((forget B).map f)
  · intro h
    have : IsIso ((Over.forget B).map ((forget B).map f)) := h
    have : IsIso ((forget B).map f) := isIso_of_reflects_iso _ (Over.forget B)
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso (forget B) ((forget B).map f) f

instance isIso_homOfPointedIso {S : Scheme.{u}} (s : S ⟶ B) {E F : EllipticCurveGeom S}
    (e : E.carrier ≅ F.carrier) (he : e.hom ≫ F.structureMap = E.structureMap)
    (h0 : E.zero ≫ e.hom = F.zero) : IsIso (homOfPointedIso s e he h0) := by
  rw [isIso_iff_isIso_base, homOfPointedIso_base]
  infer_instance

/-- The morphism of bases of an isomorphism of `Ell/B` is an isomorphism. -/
instance isIso_base {X Y : EllObj B} (f : X ⟶ Y) [IsIso f] : IsIso f.base :=
  (isIso_iff_isIso_base _ f).1 inferInstance

/-- The morphism of bases of the inverse of an isomorphism of `Ell/B` is the inverse of its morphism
of bases. -/
@[simp]
theorem inv_base {X Y : EllObj B} (f : X ⟶ Y) [IsIso f] : (inv f).base = inv f.base := by
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [← comp_base, IsIso.hom_inv_id, id_base]

section PointedIso

variable {S : Scheme.{u}} (s : S ⟶ B) {E F : EllipticCurveGeom S} (e : E.carrier ≅ F.carrier)
  (he : e.hom ≫ F.structureMap = E.structureMap) (h0 : E.zero ≫ e.hom = F.zero)

/-- **Pointed isomorphisms are isomorphisms of `Ell/B`.** An isomorphism of schemes over `S` between
two elliptic curves over a `B`-scheme `S` which preserves the zero sections gives an isomorphism of
the two objects of `Ell/B`, lying over the identity of `S`. -/
def isoOfPointedIso : (⟨S, s, E⟩ : EllObj B) ≅ ⟨S, s, F⟩ where
  hom := homOfPointedIso s e he h0
  inv := homOfPointedIso s e.symm (by simp [← he]) (by simp [← h0])
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
theorem isoOfPointedIso_hom_base : (isoOfPointedIso s e he h0).hom.base = 𝟙 S :=
  (rfl)

@[simp]
theorem isoOfPointedIso_hom_total : (isoOfPointedIso s e he h0).hom.total = e.hom :=
  (rfl)

@[simp]
theorem isoOfPointedIso_inv_base : (isoOfPointedIso s e he h0).inv.base = 𝟙 S :=
  (rfl)

@[simp]
theorem isoOfPointedIso_inv_total : (isoOfPointedIso s e he h0).inv.total = e.inv :=
  (rfl)

end PointedIso

/-- The **negation automorphism** of an object `(E/S)` of `Ell/B`: the automorphism of `(E/S)` over
the identity of `S` given by the negation morphism of `E`. -/
noncomputable def negIso (X : EllObj B) : X ≅ X :=
  isoOfPointedIso X.structureMap (asIso X.curve.neg) (by simp) (by simp)

@[simp]
theorem negIso_hom_base (X : EllObj B) : X.negIso.hom.base = 𝟙 X.base :=
  (rfl)

@[simp]
theorem negIso_hom_total (X : EllObj B) : X.negIso.hom.total = X.curve.neg :=
  (rfl)

/-- The negation automorphism composed with itself is the identity. -/
@[reassoc (attr := simp)]
theorem negIso_hom_comp_negIso_hom (X : EllObj B) : X.negIso.hom ≫ X.negIso.hom = 𝟙 X :=
  hom_ext X.curve.neg_neg

/-- The negation automorphism is its own inverse. -/
@[simp]
theorem negIso_inv (X : EllObj B) : X.negIso.inv = X.negIso.hom :=
  hom_ext X.curve.inv_neg

/-- The negation automorphism is an involution. -/
@[simp]
theorem negIso_symm (X : EllObj B) : X.negIso.symm = X.negIso :=
  Iso.ext X.negIso_inv

/-- **The automorphisms of an elliptic curve with `j ≠ 0, 1728` are `±1`**: an arrow in `Ell/B`,
over the identity of the base, from an elliptic curve with `j ≠ 0, 1728` over a field to itself is
the identity or the negation automorphism. Such an arrow is an automorphism, by
`EllObj.isIso_iff_isIso_base`. -/
theorem hom_eq_id_or_eq_negIso_hom {K : Type u} [Field K] {s : Spec (.of K) ⟶ B}
    {E : EllipticCurveGeom (Spec (.of K))} (h0 : E.j ≠ 0) (h1 : E.j ≠ 1728)
    (e : (⟨_, s, E⟩ : EllObj B) ⟶ ⟨_, s, E⟩) (he : e.base = 𝟙 _) :
    e = 𝟙 _ ∨ e = (negIso ⟨_, s, E⟩).hom := by
  let X : EllObj B := ⟨_, s, E⟩
  have : IsIso e := (isIso_iff_isIso_base _ e).mpr (he ▸ inferInstance)
  let e' : E.carrier ≅ E.carrier := ⟨e.total, (inv e).total,
    by rw [← comp_total, IsIso.hom_inv_id, id_total],
    by rw [← comp_total, IsIso.inv_hom_id, id_total]⟩
  exact (EllipticCurveGeom.hom_eq_id_or_eq_neg h0 h1 e'
    (e.total_structureMap.trans (by rw [he, Category.comp_id]))
    (e.zero_total.trans (by rw [he, Category.id_comp]))).imp
      (fun h ↦ hom_ext (h.trans X.id_total.symm))
      fun h ↦ hom_ext (h.trans X.negIso_hom_total.symm)

/-! ### Base change along an arrow of `Ell/B` -/

/-- The arrow of `Ell/B` from the base change `X.baseChangeFunctor.obj T` of `X = (S, E)` along
`T ⟶ S` to `X`, lying over the structure morphism of `T`: the arrow `baseChangeHom` along `T ⟶ S`,
whose source is `X.baseChangeFunctor.obj T` by definition. Its morphism of total spaces is the
first projection of the fibre product. -/
noncomputable def baseChangeFunctorHom (X : EllObj B) (T : Over X.base) :
    X.baseChangeFunctor.obj T ⟶ X :=
  X.baseChangeHom (T := Over.mk (T.hom ≫ X.structureMap)) (Over.homMk T.hom)

@[simp]
theorem baseChangeFunctorHom_base {X : EllObj B} (T : Over X.base) :
    (X.baseChangeFunctorHom T).base = T.hom :=
  (rfl)

@[simp]
theorem baseChangeFunctorHom_total {X : EllObj B} (T : Over X.base) :
    (X.baseChangeFunctorHom T).total = (X.curve.baseChangeIso T.hom).hom ≫ pullback.fst _ _ :=
  (rfl)

/-- **Points of a fibre product of bases lift to `Ell/B`.** Let `f : X ⟶ Z` and `f' : X' ⟶ Z` be
arrows of `Ell/B`, and let `a` and `a'` be morphisms from a scheme `T` to the bases of `X` and `X'`
with the same composite to the base of `Z`. Then `a` and `a'` are, up to an identification of `T`
with the base of an object `W` of `Ell/B`, the morphisms of bases of arrows `k : W ⟶ X` and
`k' : W ⟶ X'` with the same composite to `Z`. -/
theorem exists_comp_eq_comp {X X' Z : EllObj B} (f : X ⟶ Z) (f' : X' ⟶ Z) {T : Scheme.{u}}
    (a : T ⟶ X.base) (a' : T ⟶ X'.base) (h : a ≫ f.base = a' ≫ f'.base) :
    ∃ (W : EllObj B) (e : T ≅ W.base) (k : W ⟶ X) (k' : W ⟶ X'),
      e.hom ≫ k.base = a ∧ e.hom ≫ k'.base = a' ∧ k ≫ f = k' ≫ f' :=
  ⟨X.baseChangeFunctor.obj (Over.mk a), .refl _, X.baseChangeFunctorHom (Over.mk a),
    Hom.lift f' (X.baseChangeFunctorHom (Over.mk a) ≫ f) a' h.symm, Category.id_comp _,
    Category.id_comp _, (Hom.lift_comp _ _ _ _).symm⟩

/-- The arrows `baseChangeFunctorHom` are natural in the scheme over the base of `X`. -/
@[reassoc (attr := simp)]
theorem baseChangeFunctor_map_baseChangeFunctorHom {X : EllObj B} {T' T : Over X.base}
    (k : T' ⟶ T) :
    X.baseChangeFunctor.map k ≫ X.baseChangeFunctorHom T = X.baseChangeFunctorHom T' := by
  ext
  -- the objects of these composites are only definitionally those of the two lemmas below, so
  -- `simp` cannot rewrite with them
  exact (X.curve.baseChangeMap_baseChangeIso_hom_assoc k.left (Over.w k) _).trans
    (congrArg ((X.curve.baseChangeIso T'.hom).hom ≫ ·) (pullback.mapSnd_fst _ _ _ _ _))

/-- The component at `T` of `baseChangeFunctorIso f`: the cartesian factorisation of
`X.baseChangeFunctorHom T ≫ f` through `Y.baseChangeFunctorHom`, over the identity of `T`. -/
private noncomputable def baseChangeFunctorIsoApp {X Y : EllObj B} (f : X ⟶ Y) (T : Over X.base) :
    X.baseChangeFunctor.obj T ⟶ Y.baseChangeFunctor.obj ((Over.map f.base).obj T) :=
  Hom.lift (Y.baseChangeFunctorHom ((Over.map f.base).obj T)) (X.baseChangeFunctorHom T ≫ f)
    (𝟙 T.left) (Category.id_comp _)

@[reassoc (attr := simp)]
private theorem baseChangeFunctorIsoApp_comp {X Y : EllObj B} (f : X ⟶ Y) (T : Over X.base) :
    baseChangeFunctorIsoApp f T ≫ Y.baseChangeFunctorHom ((Over.map f.base).obj T) =
      X.baseChangeFunctorHom T ≫ f :=
  Hom.lift_comp _ _ _ _

private theorem baseChangeFunctorIsoApp_naturality {X Y : EllObj B} (f : X ⟶ Y)
    {T' T : Over X.base} (k : T' ⟶ T) :
    X.baseChangeFunctor.map k ≫ baseChangeFunctorIsoApp f T =
      baseChangeFunctorIsoApp f T' ≫ Y.baseChangeFunctor.map ((Over.map f.base).map k) :=
  -- the two morphisms of bases are `k.left ≫ 𝟙 T.left` and `𝟙 T'.left ≫ k.left` only after
  -- unfolding `baseChangeFunctor`, so they are compared by a term rather than by `simp`
  hom_ext_of_comp (Y.baseChangeFunctorHom _) (by simp)
    ((Category.comp_id k.left).trans (Category.id_comp _).symm)

/-- **Base change along an arrow of `Ell/B`.** For an arrow `f : X ⟶ Y` of `Ell/B`, the base
change of `X` along a scheme `T` over `X.base` is identified with the base change of `Y` along
the composite `T ⟶ X.base ⟶ Y.base`, naturally in `T`. The component at `T` lies over the identity
of `T` (`baseChangeFunctorIso_hom_app_base`) and is the cartesian factorisation of
`X.baseChangeFunctorHom T ≫ f` through `Y.baseChangeFunctorHom`
(`baseChangeFunctorIso_hom_app_comp`). -/
noncomputable def baseChangeFunctorIso {X Y : EllObj B} (f : X ⟶ Y) :
    X.baseChangeFunctor ≅ Over.map f.base ⋙ Y.baseChangeFunctor :=
  NatIso.ofComponents
    (fun T ↦
      have : IsIso (baseChangeFunctorIsoApp f T) :=
        (isIso_iff_isIso_base _ _).2 (inferInstanceAs (IsIso (𝟙 T.left)))
      asIso (baseChangeFunctorIsoApp f T))
    (baseChangeFunctorIsoApp_naturality f)

@[simp]
theorem baseChangeFunctorIso_hom_app_base {X Y : EllObj B} (f : X ⟶ Y) (T : Over X.base) :
    ((baseChangeFunctorIso f).hom.app T).base = 𝟙 T.left :=
  (rfl)

@[reassoc (attr := simp)]
theorem baseChangeFunctorIso_hom_app_comp {X Y : EllObj B} (f : X ⟶ Y) (T : Over X.base) :
    (baseChangeFunctorIso f).hom.app T ≫ Y.baseChangeFunctorHom ((Over.map f.base).obj T) =
      X.baseChangeFunctorHom T ≫ f :=
  baseChangeFunctorIsoApp_comp f T

/-! ### Arrows of `Ell/B` as base changes -/

/-- **Every arrow of `Ell/B` exhibits its source as a base change of its target.** For an arrow
`g : X ⟶ Y` of `Ell/B`, this is the isomorphism of `X` with the base change of `Y` along
`g.base : X.base ⟶ Y.base`. It lies over the identity of `X.base` (`isoBaseChange_hom_base`), and
its composite with the projection of the base change to `Y` is `g` (`isoBaseChange_hom_comp`). It
is the cartesian factorisation of `g` through `Y.baseChangeFunctorHom`. -/
noncomputable def isoBaseChange {X Y : EllObj B} (g : X ⟶ Y) :
    X ≅ Y.baseChangeFunctor.obj (Over.mk g.base) :=
  have : IsIso (Hom.lift (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base)
      (Category.id_comp g.base)) :=
    (isIso_iff_isIso_base _ _).2 <| (congrArg IsIso <| Hom.lift_base
      (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base) (Category.id_comp g.base)).mpr
        (IsIso.id X.base)
  asIso (Hom.lift (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base)
    (Category.id_comp g.base))

@[simp]
theorem isoBaseChange_hom_base {X Y : EllObj B} (g : X ⟶ Y) :
    (isoBaseChange g).hom.base = 𝟙 X.base :=
  Hom.lift_base (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base) (Category.id_comp g.base)

@[simp]
theorem isoBaseChange_inv_base {X Y : EllObj B} (g : X ⟶ Y) :
    (isoBaseChange g).inv.base = 𝟙 X.base := by
  rw [← IsIso.Iso.inv_hom, inv_base]
  simp only [isoBaseChange_hom_base]
  exact IsIso.inv_id

@[reassoc (attr := simp)]
theorem isoBaseChange_hom_comp {X Y : EllObj B} (g : X ⟶ Y) :
    (isoBaseChange g).hom ≫ Y.baseChangeFunctorHom (Over.mk g.base) = g :=
  Hom.lift_comp (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base) (Category.id_comp g.base)

@[reassoc (attr := simp)]
theorem isoBaseChange_inv_comp {X Y : EllObj B} (g : X ⟶ Y) :
    (isoBaseChange g).inv ≫ g = Y.baseChangeFunctorHom (Over.mk g.base) := by
  rw [Iso.inv_comp_eq, isoBaseChange_hom_comp]

/-- **Squares in `Ell/B` with cartesian bases.** Two arrows `f : X ⟶ Z` and `g : Y ⟶ Z` of `Ell/B`
complete to a commutative square of `Ell/B` whose square of bases is cartesian. -/
theorem exists_isPullback_base {X Y Z : EllObj B} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (W : EllObj B) (p : W ⟶ X) (q : W ⟶ Y),
      p ≫ f = q ≫ g ∧ IsPullback p.base q.base f.base g.base := by
  obtain ⟨W, e, p, q, hp, hq, hpq⟩ := exists_comp_eq_comp f g (pullback.fst f.base g.base)
    (pullback.snd f.base g.base) pullback.condition
  exact ⟨W, p, q, hpq, .of_iso_pullback ⟨by rw [← comp_base, hpq, comp_base]⟩ e.symm
    (by simp [← hp]) (by simp [← hq])⟩

/-- **Squares in `Ell/B` with cartesian total spaces.** Two arrows `f : X ⟶ Z` and `g : Y ⟶ Z` of
`Ell/B` complete to a commutative square of `Ell/B` whose square of total spaces is cartesian. -/
theorem exists_isPullback_total {X Y Z : EllObj B} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (W : EllObj B) (p : W ⟶ X) (q : W ⟶ Y),
      p ≫ f = q ≫ g ∧ IsPullback p.total q.total f.total g.total := by
  obtain ⟨W, p, q, hpq, hb⟩ := exists_isPullback_base f g
  refine ⟨W, p, q, hpq, .of_bot (h₁₁ := p.total) ?_ (congrArg Hom.total hpq) g.isPullback⟩
  rw [f.total_structureMap, q.total_structureMap]
  exact p.isPullback.paste_vert hb

/-- An arrow `f : X ⟶ Y_T` to a base change of `Y`, lying over `g : X ⟶ Y`, is the identification
`isoBaseChange g` of `X` with the base change of `Y` along `g.base`, followed by the base change of
the morphism of bases of `f`. -/
@[reassoc]
theorem isoBaseChange_hom_comp_baseChangeFunctor_map {X Y : EllObj B} {T : Over Y.base}
    {g : X ⟶ Y} (f : X ⟶ Y.baseChangeFunctor.obj T) (hf : f ≫ Y.baseChangeFunctorHom T = g) :
    (isoBaseChange g).hom ≫ Y.baseChangeFunctor.map (Over.homMk f.base (by
      rw [← hf, comp_base, baseChangeFunctorHom_base]
      -- the source of `Over.mk g.base` is `X.base` by definition
      rfl) : Over.mk g.base ⟶ T) = f :=
  hom_ext_of_comp (Y.baseChangeFunctorHom T) (by simp [hf]) <| by
    rw [comp_base, isoBaseChange_hom_base, baseChangeFunctor_map_base]
    -- the composite is typed over the base of `Y.baseChangeFunctor.obj (Over.mk g.base)`, which is
    -- `X.base` by definition, so `rw` cannot remove the identity
    exact Category.id_comp _

/-! ### Points of base changes -/

open MonoidalCategory MonObj

/-- **Points of a base change.** For an object `X = (S, E)` of `Ell/B` and a scheme `T` over `S`,
composing with the projection `E_T ⟶ E` identifies the group of `T`-points of the base change
`E_T` of `E` to `T` with the group of points of `E` with values in `T`. -/
noncomputable def baseChangePointsEquiv (X : EllObj B) (T : Over X.base) :
    (𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap) ≃*
      (T ⟶ Over.mk X.curve.structureMap) :=
  EllipticCurveGeom.pointsBaseChangeEquiv (X.baseChangeFunctorHom T).isPullback
    (X.baseChangeFunctorHom T).zero_total

@[simp]
theorem baseChangePointsEquiv_apply_left {X : EllObj B} {T : Over X.base}
    (P : 𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap) :
    (X.baseChangePointsEquiv T P).left = P.left ≫ (X.baseChangeFunctorHom T).total :=
  EllipticCurveGeom.pointsBaseChangeEquiv_left _ _ P

/-- **Points of base changes are natural.** Along a morphism `k : T' ⟶ T` of schemes over the base
of `X`, the base change to `E_{T'}` of a `T`-point of `E_T` corresponds to the point of `E` with
values in `T` precomposed with `k`. -/
theorem baseChangePointsEquiv_pointsPullback {X : EllObj B} {T' T : Over X.base} (k : T' ⟶ T)
    (P : 𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap) :
    X.baseChangePointsEquiv T' (EllipticCurveGeom.pointsPullback
        (X.baseChangeFunctor.map k).isPullback (X.baseChangeFunctor.map k).zero_total P) =
      k ≫ X.baseChangePointsEquiv T P := by
  ext1
  simp only [baseChangePointsEquiv_apply_left, Over.comp_left]
  rw [← baseChangeFunctor_map_baseChangeFunctorHom k, comp_total,
    EllipticCurveGeom.pointsPullback_left_comp_assoc, baseChangeFunctor_map_base]
  -- the two sides differ only in the objects through which `k.left` is typed, `T'.left` and the
  -- base `(X.baseChangeFunctor.obj T').base`, which is `T'.left` by definition
  rfl

/-! ### Elliptic curves over a product with `B` -/

section ProdCurve

variable (B) {M : Scheme.{u}} (C : EllipticCurveGeom M)

/-- **An elliptic curve over a product with `B`.** For an elliptic curve `C` over a scheme `M`, the
object of `Ell/B` given by `C` pulled back to `B × M` along the second projection, over `B` through
the first projection. Universal families, such as the universal elliptic curve with a basis of its
`3`-torsion over `M = Spec ℤ[1/3, ζ₃][μ, 1/(μ³ - 1)]`, are objects of this form. -/
-- An `abbrev`, so that its base, structure morphism and curve are reducibly the product, the first
-- projection and the base change, and morphisms into the product compose with them.
noncomputable abbrev prodCurve : EllObj B where
  base := B ⨯ M
  structureMap := prod.fst
  curve := C.baseChange prod.snd

/-- The projection from the total space of `prodCurve B C` to that of `C`. -/
noncomputable def prodCurveProj : (prodCurve B C).curve.carrier ⟶ C.carrier :=
  (C.baseChangeIso prod.snd).hom ≫ pullback.fst _ _

/-- The curve of `prodCurve B C` is the base change of `C` along the second projection. -/
theorem isPullback_prodCurveProj :
    IsPullback (prodCurveProj B C) (prodCurve B C).curve.structureMap C.structureMap prod.snd :=
  C.isPullback_baseChange prod.snd

/-- The projection `prodCurveProj B C` carries the zero section to the zero section. -/
@[reassoc]
theorem zero_prodCurveProj :
    (prodCurve B C).curve.zero ≫ prodCurveProj B C = prod.snd ≫ C.zero := by
  simp [prodCurveProj]

/-- The structure morphism of `prodCurve B C` is affine when `M` is affine. If `B` is affine too,
then so is the base `B × M`, by `AlgebraicGeometry.isAffine_prod`. -/
instance isAffineHom_prodCurve_structureMap [IsAffine M] :
    IsAffineHom (prodCurve B C).structureMap :=
  MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip inferInstance

variable {B C}

/-- **Arrows into `prodCurve B C`.** Arrows `X ⟶ prodCurve B C` of `Ell/B` correspond to the pairs
of a morphism `f : S ⟶ M` and a morphism `g` from `E` to `C` carrying the zero section to the zero
section and exhibiting `E` as the base change of `C` along `f`, for `X = (E/S)`, by composing with
the second projection and with `prodCurveProj B C`. -/
noncomputable def homProdCurveEquiv (X : EllObj B) :
    (X ⟶ prodCurve B C) ≃ {fg : (X.base ⟶ M) × (X.curve.carrier ⟶ C.carrier) //
      IsPullback fg.2 X.curve.structureMap C.structureMap fg.1 ∧
        X.curve.zero ≫ fg.2 = fg.1 ≫ C.zero} where
  toFun k := ⟨(k.base ≫ prod.snd, k.total ≫ prodCurveProj B C),
    k.isPullback.paste_horiz (isPullback_prodCurveProj B C),
    by rw [k.zero_total_assoc, zero_prodCurveProj, Category.assoc]⟩
  invFun fg :=
    { base := prod.lift X.structureMap fg.val.1
      base_structureMap := prod.lift_fst _ _
      total := (isPullback_prodCurveProj B C).lift fg.val.2
        (X.curve.structureMap ≫ prod.lift X.structureMap fg.val.1) (by simp [fg.property.1.w])
      isPullback := .of_right (by simpa using fg.property.1) (IsPullback.lift_snd _ _ _ _)
        (isPullback_prodCurveProj B C)
      zero_total := (isPullback_prodCurveProj B C).hom_ext
        (by rw [Category.assoc, IsPullback.lift_fst, Category.assoc, zero_prodCurveProj,
              prod.lift_snd_assoc]
            exact fg.property.2)
        (by simp) }
  left_inv k := EllObj.hom_ext <| (isPullback_prodCurveProj B C).hom_ext (by simp) <| by
    rw [IsPullback.lift_snd, k.total_structureMap]
    congr 1
    exact prod.hom_ext ((prod.lift_fst _ _).trans k.base_structureMap.symm) (prod.lift_snd _ _)
  right_inv fg := Subtype.ext <| Prod.ext (prod.lift_snd _ _) (IsPullback.lift_fst _ _ _ _)

/-- The morphism of bases attached to an arrow `k : X ⟶ prodCurve B C` is `k.base` followed by the
second projection. -/
@[simp]
theorem homProdCurveEquiv_apply_fst {X : EllObj B} (k : X ⟶ prodCurve B C) :
    (homProdCurveEquiv X k).val.1 = k.base ≫ prod.snd :=
  (rfl)

/-- The morphism of curves attached to an arrow `k : X ⟶ prodCurve B C` is `k.total` followed by
the projection to `C`. -/
@[simp]
theorem homProdCurveEquiv_apply_snd {X : EllObj B} (k : X ⟶ prodCurve B C) :
    (homProdCurveEquiv X k).val.2 = k.total ≫ prodCurveProj B C :=
  (rfl)

variable (B) in
/-- The point of `prodCurve B C` given by the base change of a point `R` of `C`. -/
noncomputable def prodCurvePoint (R : 𝟙_ (Over M) ⟶ Over.mk C.structureMap) :
    𝟙_ (Over (prodCurve B C).base) ⟶ Over.mk (prodCurve B C).curve.structureMap :=
  EllipticCurveGeom.pointsPullback (isPullback_prodCurveProj B C) (zero_prodCurveProj B C) R

/-- `prodCurvePoint B R` is the base change of `R` along the second projection. -/
theorem prodCurvePoint_def (R : 𝟙_ (Over M) ⟶ Over.mk C.structureMap) :
    prodCurvePoint B R =
      EllipticCurveGeom.pointsPullback (isPullback_prodCurveProj B C) (zero_prodCurveProj B C) R :=
  (rfl)

/-- The projection `prodCurveProj B C` carries the point `prodCurvePoint B R` to `R`. -/
@[reassoc (attr := simp)]
theorem prodCurvePoint_left_prodCurveProj (R : 𝟙_ (Over M) ⟶ Over.mk C.structureMap) :
    (prodCurvePoint B R).left ≫ prodCurveProj B C = prod.snd ≫ R.left :=
  EllipticCurveGeom.pointsPullback_left_comp _ _ _

/-- **Points pulled back along an arrow into `prodCurve B C`.** For an arrow
`k : X ⟶ prodCurve B C`, with corresponding pair `(f, g)` (`homProdCurveEquiv`), a point `P` of
`X` is the pullback along `k` of the point `prodCurvePoint B R` exactly when `g` carries `P` to the
pullback of `R` along `f`. -/
theorem pointsPullback_prodCurvePoint_eq_iff {X : EllObj B} (k : X ⟶ prodCurve B C)
    (R : 𝟙_ (Over M) ⟶ Over.mk C.structureMap)
    (P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) :
    EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (prodCurvePoint B R) = P ↔
      P.left ≫ (homProdCurveEquiv X k).val.2 = (homProdCurveEquiv X k).val.1 ≫ R.left := by
  rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff, homProdCurveEquiv_apply_fst,
    homProdCurveEquiv_apply_snd]
  refine ⟨fun h ↦ ?_, fun h ↦ (isPullback_prodCurveProj B C).hom_ext ?_ ?_⟩
  -- in the first two goals, the two sides differ only in whether the point `R` is typed over `M`
  -- or over the base `(𝟙_ (Over M)).left`, which is `M` by definition
  · simp only [reassoc_of% h, prodCurvePoint_left_prodCurveProj, Category.assoc]
    rfl
  · simp only [Category.assoc, h, prodCurvePoint_left_prodCurveProj]
    rfl
  · rw [Category.assoc, Category.assoc, k.total_structureMap,
      EllipticCurveGeom.left_comp_structureMap_assoc, EllipticCurveGeom.left_comp_structureMap,
      Category.comp_id]
    exact Category.id_comp _

end ProdCurve

end EllObj

end TauCeti.AlgebraicGeometry
