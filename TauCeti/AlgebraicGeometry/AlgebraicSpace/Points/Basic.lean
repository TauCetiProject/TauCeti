/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.Algebra.TensorProduct.CommonOverfield

/-!
# The points of an algebraic space

A point of an algebraic space `F` is an equivalence class of morphisms `Spec K ⟶ F` from spectra
of fields. Two such morphisms `x : Spec K ⟶ F` and `y : Spec L ⟶ F` are equivalent if there are
field extensions `K → Ω` and `L → Ω` for which `x` and `y` have the same image in `F(Spec Ω)`
(Stacks, Definition 66.4.1 (03BU)). The set of points is `Spaces.pointSet F`. The definition uses
only the values of `F` on spectra of fields, so it is made for every presheaf on schemes; the
topology is in `TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Topology`.

A morphism `Spec K ⟶ F` is given, by the Yoneda lemma, as an element of `F(Spec K)`. Fields are
taken in the universe `u` of the schemes, so `pointSet F` lies in `Type (u + 1)`, like the point set
`SchPseudofunctor.pointSet` of a stack.

A morphism `a : h_U ⟶ F` from a scheme induces a map `pointSet.ofHom a : U → pointSet F`, sending
`u` to the class of `Spec κ(u) ⟶ U ⟶ F`. For `F = h_X` and `a` the identity this map is a
bijection: the points of a scheme are the points of its functor of points (Stacks, Lemma 66.4.2
(03BV)). It is the main tool for computing with points: every point is of the form
`pointSet.ofHom a u`, and if the scheme `W` represents `U ×_F V` then `u : U` and `v : V` have the
same image in `pointSet F` exactly when they lift to a common point of `W`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.pointSet F`: the set of points of `F`.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.mk`: the point represented by an element of
  `F(Spec K)`.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.map`: the map on points induced by a morphism.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.ofHom`: the map `U → pointSet F` induced by a
  morphism from a scheme.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.pointSet.bijective_ofHom_id`: the points of the functor of
  points of a scheme `X` are the points of `X`.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.exists_map_eq_map_eq`: the map
  `|F ×_H G| → |F| ×_{|H|} |G|` is surjective (Stacks, Lemma 66.4.3 (03H4)).
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.ofHom_eq_ofHom_iff`: the points `u : U` and `v : V`
  have the same image in `F` exactly when a point of `U ×_F V` lies over both.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.surjective_map_iff`: a morphism representable by
  schemes is surjective exactly when it is surjective on points (Stacks, Lemma 66.4.4 (03H5)).
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.surjective_ofHom`: an étale atlas is surjective on
  points.

## References

* [Stacks Project, Definition 66.4.1](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Lemma 66.4.2](https://stacks.math.columbia.edu/tag/03BV)
* [Stacks Project, Lemma 66.4.3](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Lemma 66.4.4](https://stacks.math.columbia.edu/tag/03H5)
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- A field `K` together with an element of `F(Spec K)`, that is, a morphism `Spec K ⟶ F`. These
are the representatives of the points of `F`. -/
structure FieldValuedPoint (F : SchemePresheaf.{u}) where
  /-- The field over which the point is defined. -/
  K : Type u
  /-- The field structure. -/
  [field : Field K]
  /-- The element of `F(Spec K)`. -/
  pt : F.obj (op (Spec (.of K)))

attribute [instance] FieldValuedPoint.field

namespace FieldValuedPoint

variable {F : SchemePresheaf.{u}}

/-- Two field-valued points are related if they have the same image in `F(Spec Ω)` for some common
extension `Ω` of their fields. -/
def Related (x y : FieldValuedPoint F) : Prop :=
  ∃ (Ω : Type u) (_ : Field Ω) (i : x.K →+* Ω) (j : y.K →+* Ω),
    F.map (Spec.map (CommRingCat.ofHom i)).op x.pt = F.map (Spec.map (CommRingCat.ofHom j)).op y.pt

theorem Related.refl (x : FieldValuedPoint F) : x.Related x :=
  ⟨x.K, inferInstance, .id _, .id _, rfl⟩

theorem Related.symm {x y : FieldValuedPoint F} : x.Related y → y.Related x :=
  fun ⟨Ω, _, i, j, h⟩ ↦ ⟨Ω, inferInstance, j, i, h.symm⟩

/-- Transitivity uses a common extension of the two witness fields over the middle field. -/
theorem Related.trans {x y z : FieldValuedPoint F} (hxy : x.Related y) (hyz : y.Related z) :
    x.Related z := by
  obtain ⟨L, _, i, j, h⟩ := hxy
  obtain ⟨M, _, j', k, h'⟩ := hyz
  obtain ⟨Ω, _, r, s, hrs⟩ := Algebra.TensorProduct.exists_ringHom_comp_eq_comp j j'
  refine ⟨Ω, inferInstance, r.comp i, s.comp k, ?_⟩
  have key {N P Q : Type u} [Field N] [Field P] [Field Q] (f : N →+* P) (g : P →+* Q)
      (w : F.obj (op (Spec (.of N)))) :
      F.map (Spec.map (CommRingCat.ofHom (g.comp f))).op w =
        F.map (Spec.map (CommRingCat.ofHom g)).op
          (F.map (Spec.map (CommRingCat.ofHom f)).op w) := by
    simp [CommRingCat.ofHom_comp]
  rw [key, h, ← key, hrs, key, h', ← key]

/-- The equivalence relation on field-valued points whose classes are the points of `F`. -/
def setoid (F : SchemePresheaf.{u}) : Setoid (FieldValuedPoint F) :=
  ⟨Related, .refl, .symm, .trans⟩

end FieldValuedPoint

/-- The set of points `|F|` of an algebraic space `F` (Stacks, Definition 66.4.1 (03BU)): classes
of morphisms `Spec K ⟶ F` from spectra of fields, two being identified when they agree over a common
extension of their fields. The definition makes sense for every presheaf on schemes. -/
def pointSet (F : SchemePresheaf.{u}) : Type (u + 1) :=
  Quotient (FieldValuedPoint.setoid F)

namespace pointSet

variable {F G H : SchemePresheaf.{u}} {U V : Scheme.{u}}

section mk

variable {K L : Type u} [Field K] [Field L]

/-- The point of `F` represented by an element of `F(Spec K)`, for a field `K`. -/
def mk (x : F.obj (op (Spec (.of K)))) : pointSet F :=
  Quotient.mk (FieldValuedPoint.setoid F) ⟨K, x⟩

/-- Two morphisms from spectra of fields represent the same point exactly when they agree over a
common extension of the fields. -/
theorem mk_eq_mk_iff {x : F.obj (op (Spec (.of K)))} {y : F.obj (op (Spec (.of L)))} :
    mk x = mk y ↔ ∃ (Ω : Type u) (_ : Field Ω) (i : K →+* Ω) (j : L →+* Ω),
      F.map (Spec.map (CommRingCat.ofHom i)).op x = F.map (Spec.map (CommRingCat.ofHom j)).op y :=
  Quotient.eq (r := FieldValuedPoint.setoid F)

/-- Every point is represented by a morphism from the spectrum of a field. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : pointSet F → Prop}
    (mk : ∀ (K : Type u) [Field K] (x : F.obj (op (Spec (.of K)))), P (mk x)) (p : pointSet F) :
    P p :=
  Quotient.ind (fun x ↦ mk x.K x.pt) p

/-- Extending the field does not change the point. -/
@[simp]
theorem mk_map (i : K →+* L) (x : F.obj (op (Spec (.of K)))) :
    mk (F.map (Spec.map (CommRingCat.ofHom i)).op x) = mk x :=
  mk_eq_mk_iff.2 ⟨L, inferInstance, .id L, i, by simp⟩

end mk

section map

/-- The map on points induced by a morphism `f : F ⟶ G`: compose with `f`. -/
def map (f : F ⟶ G) : pointSet F → pointSet G :=
  Quotient.lift (fun x ↦ mk (f.app _ x.pt)) fun x y ⟨Ω, _, i, j, h⟩ ↦
    mk_eq_mk_iff.2 ⟨Ω, inferInstance, i, j, by
      rw [← NatTrans.naturality_apply, h, NatTrans.naturality_apply]⟩

@[simp]
theorem map_mk (f : F ⟶ G) {K : Type u} [Field K] (x : F.obj (op (Spec (.of K)))) :
    map f (mk x) = mk (f.app _ x) :=
  (rfl)

@[simp]
theorem map_id : map (𝟙 F) = id := by
  ext p
  induction p with | mk K x => simp

theorem map_comp (f : F ⟶ G) (g : G ⟶ H) : map (f ≫ g) = map g ∘ map f := by
  ext p
  induction p with | mk K x => simp

@[simp]
theorem map_map (f : F ⟶ G) (g : G ⟶ H) (p : pointSet F) :
    map g (map f p) = map (f ≫ g) p :=
  congrFun (map_comp f g).symm p

/-- A monomorphism is injective on points: morphisms `Spec Ω ⟶ F` are determined by their
composite with it. -/
theorem injective_map (f : F ⟶ G) [Mono f] : Function.Injective (map f) := by
  intro p q h
  induction p with | mk K x =>
  induction q with | mk L y =>
  rw [map_mk, map_mk, mk_eq_mk_iff] at h
  obtain ⟨Ω, _, i, j, h⟩ := h
  refine mk_eq_mk_iff.2 ⟨Ω, inferInstance, i, j, injective_of_mono (f.app _) ?_⟩
  rw [NatTrans.naturality_apply, h, NatTrans.naturality_apply]

/-- An isomorphism is bijective on points. -/
theorem bijective_map_of_isIso (f : F ⟶ G) [IsIso f] : Function.Bijective (map f) :=
  ⟨injective_map f, fun p ↦ ⟨map (inv f) p, by simp⟩⟩

/-- **Points of a fibre product** (Stacks, Lemma 66.4.3 (03H4)): for a fibre product `P` of
`f : F ⟶ H` and `g : G ⟶ H`, the map `|P| → |F| ×_{|H|} |G|` is surjective. Points of `F` and `G`
with the same image in `H` are represented over a common field, where they glue. -/
theorem exists_map_eq_map_eq {P : SchemePresheaf.{u}} {fst : P ⟶ F} {snd : P ⟶ G} {f : F ⟶ H}
    {g : G ⟶ H} (h : IsPullback fst snd f g) {p : pointSet F} {q : pointSet G}
    (hpq : map f p = map g q) : ∃ r, map fst r = p ∧ map snd r = q := by
  induction p with | mk K x =>
  induction q with | mk L y =>
  rw [map_mk, map_mk, mk_eq_mk_iff] at hpq
  obtain ⟨Ω, _, i, j, hΩ⟩ := hpq
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at hΩ
  obtain ⟨z, hx, hy⟩ := Types.exists_of_isPullback (h.app (op (Spec (.of Ω)))) _ _ hΩ
  exact ⟨mk z, by rw [map_mk, hx, mk_map], by rw [map_mk, hy, mk_map]⟩

/-- **Points of a fibre product** (Stacks, Lemma 66.4.3 (03H4)): the canonical map
`|F ×_H G| → |F| ×_{|H|} |G|` is surjective. It is not injective in general, already for
schemes. -/
theorem surjective_pullback (f : F ⟶ H) (g : G ⟶ H) :
    Function.Surjective fun r : pointSet (pullback f g) ↦
      (⟨(map (pullback.fst f g) r, map (pullback.snd f g) r), by simp [pullback.condition]⟩ :
        Function.Pullback (map f) (map g)) := by
  rintro ⟨⟨p, q⟩, hpq⟩
  obtain ⟨r, rfl, rfl⟩ := exists_map_eq_map_eq (IsPullback.of_hasPullback f g) hpq
  exact ⟨r, rfl⟩

end map

section ofHom

/-- The map `U → |F|` induced by a morphism `a : h_U ⟶ F` from a scheme `U`: it sends `u` to the
point represented by `Spec κ(u) ⟶ U ⟶ F`. -/
def ofHom (a : yoneda.obj U ⟶ F) (u : U) : pointSet F :=
  mk (K := U.residueField u) (a.app _ (U.fromSpecResidueField u))

/-- For `p : Spec K ⟶ U`, the image of the point `p s` of `U` is represented by the composite
`Spec K ⟶ U ⟶ F`. Every point `s` of `Spec K` is allowed, though there is only one. -/
theorem ofHom_apply_eq_mk (a : yoneda.obj U ⟶ F) {K : Type u} [Field K] (p : Spec (.of K) ⟶ U)
    (s : Spec (.of K)) : ofHom a (p s) = mk (a.app _ p) := by
  obtain rfl : s = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K U p
  set d := Scheme.descResidueField (Scheme.stalkClosedPointTo p)
  refine (mk_map d.hom _).symm.trans (congrArg mk ?_)
  rw [← NatTrans.naturality_apply]
  exact congrArg _ h

/-- A point represented by `x : F(Spec K)` is the image of the point of `Spec K`. -/
theorem ofHom_yonedaEquiv_symm {K : Type u} [Field K] (x : F.obj (op (Spec (.of K))))
    (s : Spec (.of K)) : ofHom (yonedaEquiv.symm x) s = mk x := by
  simpa [yonedaEquiv_symm_app_apply] using ofHom_apply_eq_mk (yonedaEquiv.symm x) (𝟙 _) s

/-- Every point of `F` is in the image of a morphism from a scheme, for instance the spectrum of a
field. -/
theorem exists_ofHom_eq (p : pointSet F) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F) (u : U), ofHom a u = p := by
  induction p with | mk K x =>
  obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
  exact ⟨_, _, s, ofHom_yonedaEquiv_symm x s⟩

@[simp]
theorem map_ofHom (a : yoneda.obj U ⟶ F) (f : F ⟶ G) (u : U) :
    map f (ofHom a u) = ofHom (a ≫ f) u :=
  (rfl)

@[simp]
theorem ofHom_yoneda_map_comp (g : V ⟶ U) (a : yoneda.obj U ⟶ F) (v : V) :
    ofHom (yoneda.map g ≫ a) v = ofHom a (g v) := by
  let s : Spec (V.residueField v) := default
  have hs : (V.fromSpecResidueField v ≫ g) s = g v := by simp
  rw [← hs]
  exact (ofHom_apply_eq_mk a (K := V.residueField v) (V.fromSpecResidueField v ≫ g) s).symm

/-- The map on points induced by a morphism of schemes `g`, followed by the identification of the
points of a scheme with those of its functor of points. -/
@[simp]
theorem ofHom_yoneda_map (g : V ⟶ U) (v : V) :
    ofHom (yoneda.map g) v = ofHom (𝟙 (yoneda.obj U)) (g v) := by
  simpa using ofHom_yoneda_map_comp g (𝟙 (yoneda.obj U)) v

/-- The points of the functor of points of a scheme `X` are the points of `X` (Stacks, Lemma
66.4.2 (03BV)). -/
theorem bijective_ofHom_id (X : Scheme.{u}) : Function.Bijective (ofHom (𝟙 (yoneda.obj X))) := by
  refine ⟨fun x y h ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨Ω, _, i, j, h⟩ := mk_eq_mk_iff.1 h
    -- Both sides are morphisms `Spec Ω ⟶ X`, with images `x` and `y`.
    have h' : Spec.map (CommRingCat.ofHom i) ≫ X.fromSpecResidueField x =
      Spec.map (CommRingCat.ofHom j) ≫ X.fromSpecResidueField y := h
    obtain ⟨s⟩ : Nonempty (Spec (.of Ω)) := inferInstance
    have hs := congrArg (fun φ : Spec (.of Ω) ⟶ X ↦ φ s) h'
    simp only [Scheme.Hom.comp_apply] at hs
    exact (X.fromSpecResidueField_apply x _).symm.trans
      (hs.trans (X.fromSpecResidueField_apply y _))
  · induction p with | mk K x =>
    obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
    let f : Spec (.of K) ⟶ X := x
    exact ⟨f s, ofHom_apply_eq_mk (𝟙 (yoneda.obj X)) f s⟩

@[simp]
theorem ofHom_id_inj {X : Scheme.{u}} {x y : X} :
    ofHom (𝟙 (yoneda.obj X)) x = ofHom (𝟙 (yoneda.obj X)) y ↔ x = y :=
  (bijective_ofHom_id X).injective.eq_iff

/-- If the scheme `W` represents the fibre product of `a : h_U ⟶ F` and a morphism `f : G ⟶ F`,
then every pair of a point `u` of `U` and a point `q` of `G` with the same image in `F` comes from
a point of `W`. -/
theorem exists_apply_eq_ofHom_eq {W : Scheme.{u}} {f : G ⟶ F} {a : yoneda.obj U ⟶ F}
    {fst : yoneda.obj W ⟶ G} {snd : W ⟶ U} (h : IsPullback fst (yoneda.map snd) f a)
    {q : pointSet G} {u : U} (hqu : map f q = ofHom a u) :
    ∃ w : W, ofHom fst w = q ∧ snd w = u := by
  obtain ⟨r, rfl, hr⟩ := exists_map_eq_map_eq h (q := ofHom (𝟙 _) u) (by simpa using hqu)
  obtain ⟨w, rfl⟩ := (bijective_ofHom_id W).surjective r
  refine ⟨w, by simp, ofHom_id_inj.1 ?_⟩
  rw [← hr, map_ofHom, Category.id_comp, ofHom_yoneda_map]

/-- **When two points of schemes have the same image.** If the scheme `W` represents the fibre
product `U ×_F V`, then `u : U` and `v : V` have the same image in `|F|` exactly when some point of
`W` lies over both. For an étale atlas `U = V`, this describes `|F|` as the quotient of `U` by the
image of the étale equivalence relation `W ⇉ U`. -/
theorem ofHom_eq_ofHom_iff {W : Scheme.{u}} {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ F}
    {fst : W ⟶ U} {snd : W ⟶ V} (h : IsPullback (yoneda.map fst) (yoneda.map snd) a b) {u : U}
    {v : V} : ofHom a u = ofHom b v ↔ ∃ w : W, fst w = u ∧ snd w = v := by
  refine ⟨fun huv ↦ ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := exists_apply_eq_ofHom_eq h (q := ofHom (𝟙 _) u) (by simpa using huv)
    refine ⟨w, ofHom_id_inj.1 ?_, rfl⟩
    rw [← hw, ofHom_yoneda_map]
  · rintro ⟨w, rfl, rfl⟩
    rw [← ofHom_yoneda_map_comp, h.w, ofHom_yoneda_map_comp]

end ofHom

/-- A morphism `f : F ⟶ G` representable by schemes is surjective, meaning that its base changes to
schemes are, exactly when it is surjective on points (Stacks, Lemma 66.4.4 (03H5)). -/
theorem surjective_map_iff {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    Function.Surjective (map f) ↔ MorphismProperty.presheaf @Surjective f := by
  refine ⟨fun h ↦ MorphismProperty.relative_of_snd hf fun T g ↦ ⟨fun t ↦ ?_⟩, fun h p ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h (ofHom g t)
    obtain ⟨w, -, hw⟩ := exists_apply_eq_ofHom_eq (hf.isPullback g) hq
    exact ⟨w, hw⟩
  · obtain ⟨T, g, t, rfl⟩ := exists_ofHom_eq p
    have := h.property_snd g
    obtain ⟨w, rfl⟩ := (hf.snd g).surjective t
    exact ⟨ofHom (hf.fst g) w, by rw [map_ofHom, hf.w g, ofHom_yoneda_map_comp]⟩

/-- A morphism `a : h_U ⟶ F` whose base changes to schemes are surjective induces a surjective map
`U → |F|`. -/
theorem surjective_ofHom {a : yoneda.obj U ⟶ F} (ha : MorphismProperty.presheaf @Surjective a) :
    Function.Surjective (ofHom a) := by
  intro p
  obtain ⟨q, rfl⟩ := (surjective_map_iff ha.rep).2 ha p
  obtain ⟨u, rfl⟩ := (bijective_ofHom_id U).surjective q
  exact ⟨u, by simp⟩

end pointSet

/-- **An étale atlas is surjective on points** (Stacks, Lemma 66.4.4 (03H5)). -/
theorem EtaleAtlas.surjective_ofHom {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) : Function.Surjective (pointSet.ofHom a) :=
  pointSet.surjective_ofHom ha.surjective

end TauCeti.AlgebraicGeometry.Spaces
