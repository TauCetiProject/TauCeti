/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The points of an algebraic space

A point of an algebraic space `F` is an equivalence class of morphisms `Spec K ⟶ F` from spectra
of fields. Two such morphisms `x : Spec K ⟶ F` and `y : Spec L ⟶ F` are equivalent if there are
field extensions `K → Ω` and `L → Ω` for which `x` and `y` have the same image in `F(Spec Ω)`
(Stacks, Definition 66.4.1 (03BU)). The set of points is `Spaces.pointSet F`. The definition uses
only the values of `F` on spectra of fields, so it is made for every presheaf on schemes; the
topology is in `TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Topology`.

A morphism `Spec K ⟶ F` is given, by the Yoneda lemma, as an element of `F(Spec K)`. Fields are
taken in the universe `u` of the schemes, so `pointSet F` lies in `Type (u + 1)`. By definition it
is the point set `SchPseudofunctor.pointSet` of the pseudofunctor with discrete fibres defined by
`F`.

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
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.lift`: a function of the representatives which is
  unchanged by extending the field descends to points.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.map`: the map on points induced by a morphism.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.ofHom`: the map `U → pointSet F` induced by a
  morphism from a scheme.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.ofPresheafEquiv`: the identification of `pointSet F`
  with the point set of the pseudofunctor defined by `F`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.pointSet.ofHom_id_bijective`: the points of the functor of
  points of a scheme `X` are the points of `X`.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.exists_map_eq_map_eq`: the map
  `|F ×_H G| → |F| ×_{|H|} |G|` is surjective (Stacks, Lemma 66.4.3 (03H4)).
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.ofHom_eq_ofHom_iff`: the points `u : U` and `v : V`
  have the same image in `F` exactly when a point of `U ×_F V` lies over both.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.map_surjective_iff`: a morphism representable by
  schemes is surjective exactly when it is surjective on points (Stacks, Lemma 66.4.4 (03H5)).
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.ofHom_surjective`: an étale atlas is surjective on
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

universe u v

/-- The set of points `|F|` of an algebraic space `F` (Stacks, Definition 66.4.1 (03BU)): classes
of morphisms `Spec K ⟶ F` from spectra of fields, two being identified when they agree over a common
extension of their fields. This is the point set of the pseudofunctor with discrete fibres defined
by `F`, in which isomorphisms are equalities of sections. The definition makes sense for every
presheaf on schemes. -/
def pointSet (F : SchemePresheaf.{u}) : Type (u + 1) :=
  SchPseudofunctor.pointSet (Pseudofunctor.ofPresheaf.{u + 1} F)

namespace pointSet

variable {F G H : SchemePresheaf.{u}} {U V : Scheme.{u}}

section mk

/-- Field-valued objects of the pseudofunctor defined by `F` are related exactly when the
corresponding sections of `F` agree over a common extension of the fields. -/
private theorem related_iff_exists_map_eq
    {x y : SchPseudofunctor.FieldValuedObject (Pseudofunctor.ofPresheaf.{u + 1} F)} :
    x.Related y ↔ ∃ (Ω : Type u) (_ : Field Ω) (i : x.K →+* Ω) (j : y.K →+* Ω),
      F.map (Spec.map (CommRingCat.ofHom i)).op (Pseudofunctor.ofPresheaf.objEquiv _ x.obj) =
        F.map (Spec.map (CommRingCat.ofHom j)).op (Pseudofunctor.ofPresheaf.objEquiv _ y.obj) := by
  rw [SchPseudofunctor.FieldValuedObject.related_iff]
  refine exists_congr fun Ω ↦ exists_congr fun _ ↦ exists_congr fun i ↦ exists_congr fun j ↦ ?_
  have hx := Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
    (Spec.map (CommRingCat.ofHom i)).op.toLoc x.obj
  have hy := Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
    (Spec.map (CommRingCat.ofHom j)).op.toLoc y.obj
  exact ⟨fun ⟨e⟩ ↦ hx.symm.trans ((Pseudofunctor.ofPresheaf.eq_of_hom e.hom).trans hy),
    fun h ↦ ⟨Pseudofunctor.ofPresheaf.isoMk (hx.trans (h.trans hy.symm))⟩⟩

variable {K L : Type u} [Field K] [Field L]

/-- The point of `F` represented by an element of `F(Spec K)`, for a field `K`. -/
def mk (x : F.obj (op (Spec (.of K)))) : pointSet F :=
  SchPseudofunctor.FieldValuedObject.toPoint (X := Pseudofunctor.ofPresheaf.{u + 1} F)
    ⟨K, (Pseudofunctor.ofPresheaf.objEquiv _).symm x⟩

/-- Two morphisms from spectra of fields represent the same point exactly when they agree over a
common extension of the fields. -/
theorem mk_eq_mk_iff {x : F.obj (op (Spec (.of K)))} {y : F.obj (op (Spec (.of L)))} :
    mk x = mk y ↔ ∃ (Ω : Type u) (_ : Field Ω) (i : K →+* Ω) (j : L →+* Ω),
      F.map (Spec.map (CommRingCat.ofHom i)).op x = F.map (Spec.map (CommRingCat.ofHom j)).op y :=
  SchPseudofunctor.FieldValuedObject.toPoint_eq_iff.trans <|
    related_iff_exists_map_eq.trans <| by simp only [Equiv.apply_symm_apply]

/-- Every point is represented by a morphism from the spectrum of a field. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : pointSet F → Prop}
    (mk : ∀ (K : Type u) [Field K] (x : F.obj (op (Spec (.of K)))), P (mk x)) (p : pointSet F) :
    P p :=
  SchPseudofunctor.pointSetInductionOn p fun x ↦
    mk x.K (Pseudofunctor.ofPresheaf.objEquiv _ x.obj)

/-- Extending the field does not change the point. -/
@[simp]
theorem mk_map (i : K →+* L) (x : F.obj (op (Spec (.of K)))) :
    mk (F.map (Spec.map (CommRingCat.ofHom i)).op x) = mk x :=
  mk_eq_mk_iff.2 ⟨L, inferInstance, .id L, i, by simp⟩

/-- A function of field-valued sections of `F` which is unchanged by extending the field descends to
the points of `F`. -/
def lift {A : Sort v} (f : ∀ (K : Type u) [Field K], F.obj (op (Spec (.of K))) → A)
    (hf : ∀ {K L : Type u} [Field K] [Field L] (i : K →+* L) (x : F.obj (op (Spec (.of K)))),
      f L (F.map (Spec.map (CommRingCat.ofHom i)).op x) = f K x) : pointSet F → A :=
  SchPseudofunctor.pointSetLift (fun x ↦ f x.K (Pseudofunctor.ofPresheaf.objEquiv _ x.obj))
    fun x y h ↦ by
      obtain ⟨Ω, _, i, j, h⟩ := related_iff_exists_map_eq.1 h
      rw [← hf i, h, hf j]

/-- The descended function is the given function on each representative. -/
@[simp]
theorem lift_mk {A : Sort v} (f : ∀ (K : Type u) [Field K], F.obj (op (Spec (.of K))) → A)
    (hf : ∀ {K L : Type u} [Field K] [Field L] (i : K →+* L) (x : F.obj (op (Spec (.of K)))),
      f L (F.map (Spec.map (CommRingCat.ofHom i)).op x) = f K x)
    (x : F.obj (op (Spec (.of K)))) : lift f hf (mk x) = f K x :=
  SchPseudofunctor.pointSetLift_toPoint _ _ _

end mk

section map

/-- The map on points induced by a morphism `f : F ⟶ G`: compose with `f`. -/
def map (f : F ⟶ G) : pointSet F → pointSet G :=
  SchPseudofunctor.pointSetMap (Pseudofunctor.ofPresheafMap f)

@[simp]
theorem map_mk (f : F ⟶ G) {K : Type u} [Field K] (x : F.obj (op (Spec (.of K)))) :
    map f (mk x) = mk (f.app _ x) := by
  refine (SchPseudofunctor.pointSetMap_toPoint _ _).trans (congrArg (fun y ↦
    SchPseudofunctor.FieldValuedObject.toPoint ⟨K, y⟩)
      ((Pseudofunctor.ofPresheaf.objEquiv _).injective ?_))
  rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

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

/-- A morphism which is injective on sections over the spectra of fields is injective on points. -/
theorem map_injective_of_app_injective (f : F ⟶ G)
    (hf : ∀ (K : Type u) [Field K], Function.Injective (f.app (op (Spec (.of K))))) :
    Function.Injective (map f) :=
  SchPseudofunctor.pointSetMap_injective _ fun K _ ↦
    ⟨(Pseudofunctor.full_ofPresheafMap_app_iff f _).2 (hf K), inferInstance⟩

/-- A monomorphism is injective on points: morphisms `Spec Ω ⟶ F` are determined by their
composite with it. -/
theorem map_injective (f : F ⟶ G) [Mono f] : Function.Injective (map f) :=
  map_injective_of_app_injective f fun _ _ ↦ injective_of_mono (f.app _)

/-- An isomorphism is bijective on points. -/
theorem map_bijective_of_isIso (f : F ⟶ G) [IsIso f] : Function.Bijective (map f) :=
  ⟨map_injective f, fun p ↦ ⟨map (inv f) p, by simp⟩⟩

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
theorem map_fst_map_snd_surjective (f : F ⟶ H) (g : G ⟶ H) :
    Function.Surjective fun r : pointSet (pullback f g) ↦
      (⟨(map (pullback.fst f g) r, map (pullback.snd f g) r), by simp [pullback.condition]⟩ :
        Function.Pullback (map f) (map g)) := by
  rintro ⟨⟨p, q⟩, hpq⟩
  obtain ⟨r, rfl, rfl⟩ := exists_map_eq_map_eq (IsPullback.of_hasPullback f g) hpq
  exact ⟨r, rfl⟩

/-- For a fibre product `P` of `f : F ⟶ H` and `g : G ⟶ H`, the inverse image in `|G|` of the image
of a set `W` of points of `F` is the image of the inverse image of `W` in `|P|`. -/
theorem preimage_map_image_map {P : SchemePresheaf.{u}} {fst : P ⟶ F} {snd : P ⟶ G} {f : F ⟶ H}
    {g : G ⟶ H} (h : IsPullback fst snd f g) (W : Set (pointSet F)) :
    map g ⁻¹' (map f '' W) = map snd '' (map fst ⁻¹' W) := by
  ext q
  constructor
  · rintro ⟨p, hp, hpq⟩
    obtain ⟨r, rfl, hr⟩ := exists_map_eq_map_eq h hpq
    exact ⟨r, hp, hr⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, hr, by rw [map_map, map_map, h.w]⟩

end map

section ofPresheaf

/-- The points of the pseudofunctor with discrete fibres defined by `F`, in the sense of
`SchPseudofunctor.pointSet`, are the points of `F`. -/
def ofPresheafEquiv (F : SchemePresheaf.{u}) :
    SchPseudofunctor.pointSet (Pseudofunctor.ofPresheaf.{u + 1} F) ≃ pointSet F :=
  .refl _

@[simp]
theorem ofPresheafEquiv_toPoint
    (x : SchPseudofunctor.FieldValuedObject (Pseudofunctor.ofPresheaf.{u + 1} F)) :
    ofPresheafEquiv F x.toPoint = mk (Pseudofunctor.ofPresheaf.objEquiv _ x.obj) :=
  (rfl)

/-- The bijection between the points of the pseudofunctor of `F` and the points of `F` is natural
in `F`. -/
@[simp]
theorem ofPresheafEquiv_pointSetMap (f : F ⟶ G)
    (p : SchPseudofunctor.pointSet (Pseudofunctor.ofPresheaf.{u + 1} F)) :
    ofPresheafEquiv G (SchPseudofunctor.pointSetMap (Pseudofunctor.ofPresheafMap f) p) =
      map f (ofPresheafEquiv F p) :=
  (rfl)

end ofPresheaf

section ofHom

/-- The map `U → |F|` induced by a morphism `a : h_U ⟶ F` from a scheme `U`: it sends `u` to the
point represented by `Spec κ(u) ⟶ U ⟶ F`. -/
def ofHom (a : yoneda.obj U ⟶ F) (u : U) : pointSet F :=
  mk (K := U.residueField u) (a.app _ (U.fromSpecResidueField u))

/-- The image of `u : U` is represented by `Spec κ(u) ⟶ U ⟶ F`. -/
theorem ofHom_eq_mk (a : yoneda.obj U ⟶ F) (u : U) :
    ofHom a u = mk (K := U.residueField u) (a.app _ (U.fromSpecResidueField u)) :=
  (rfl)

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
@[simp]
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
    map f (ofHom a u) = ofHom (a ≫ f) u := by
  rw [ofHom_eq_mk, ofHom_eq_mk, map_mk, NatTrans.comp_app, types_comp_apply]

@[simp]
theorem ofHom_yoneda_map_comp (g : V ⟶ U) (a : yoneda.obj U ⟶ F) (v : V) :
    ofHom (yoneda.map g ≫ a) v = ofHom a (g v) := by
  let s : Spec (V.residueField v) := default
  have hs : (V.fromSpecResidueField v ≫ g) s = g v := by simp
  rw [← hs, ofHom_apply_eq_mk a (K := V.residueField v) (V.fromSpecResidueField v ≫ g) s,
    ofHom_eq_mk]
  simp only [NatTrans.comp_app, types_comp_apply, yoneda_map_app, TypeCat.ofHom_apply]

/-- The map on points induced by a morphism of schemes `g`, followed by the identification of the
points of a scheme with those of its functor of points. -/
@[simp]
theorem ofHom_yoneda_map (g : V ⟶ U) (v : V) :
    ofHom (yoneda.map g) v = ofHom (𝟙 (yoneda.obj U)) (g v) := by
  simpa using ofHom_yoneda_map_comp g (𝟙 (yoneda.obj U)) v

/-- The points of the functor of points of a scheme `X` are the points of `X` (Stacks, Lemma
66.4.2 (03BV)). -/
theorem ofHom_id_bijective (X : Scheme.{u}) : Function.Bijective (ofHom (𝟙 (yoneda.obj X))) := by
  refine ⟨fun x y h ↦ ?_, fun p ↦ ?_⟩
  · rw [ofHom_eq_mk, ofHom_eq_mk, mk_eq_mk_iff] at h
    obtain ⟨Ω, _, i, j, h⟩ := h
    -- The sections of `h_X` over `Spec Ω` are by definition the morphisms `Spec Ω ⟶ X`. The two
    -- sides are such morphisms, with images `x` and `y`.
    have h' : Spec.map (CommRingCat.ofHom i) ≫ X.fromSpecResidueField x =
      Spec.map (CommRingCat.ofHom j) ≫ X.fromSpecResidueField y := h
    obtain ⟨s⟩ : Nonempty (Spec (.of Ω)) := inferInstance
    have hs := congrArg (fun φ : Spec (.of Ω) ⟶ X ↦ φ s) h'
    simp only [Scheme.Hom.comp_apply] at hs
    exact (X.fromSpecResidueField_apply x _).symm.trans
      (hs.trans (X.fromSpecResidueField_apply y _))
  · induction p with | mk K x =>
    obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
    -- Again `x` is by definition a morphism `Spec K ⟶ X`.
    let f : Spec (.of K) ⟶ X := x
    exact ⟨f s, ofHom_apply_eq_mk (𝟙 (yoneda.obj X)) f s⟩

@[simp]
theorem ofHom_id_inj {X : Scheme.{u}} {x y : X} :
    ofHom (𝟙 (yoneda.obj X)) x = ofHom (𝟙 (yoneda.obj X)) y ↔ x = y :=
  (ofHom_id_bijective X).injective.eq_iff

/-- If the scheme `W` represents the fibre product of `a : h_U ⟶ F` and a morphism `f : G ⟶ F`,
then every pair of a point `u` of `U` and a point `q` of `G` with the same image in `F` comes from
a point of `W`. -/
theorem exists_ofHom_eq_apply_eq {W : Scheme.{u}} {f : G ⟶ F} {a : yoneda.obj U ⟶ F}
    {fst : yoneda.obj W ⟶ G} {snd : W ⟶ U} (h : IsPullback fst (yoneda.map snd) f a)
    {q : pointSet G} {u : U} (hqu : map f q = ofHom a u) :
    ∃ w : W, ofHom fst w = q ∧ snd w = u := by
  obtain ⟨r, rfl, hr⟩ := exists_map_eq_map_eq h (q := ofHom (𝟙 _) u) (by simpa using hqu)
  obtain ⟨w, rfl⟩ := (ofHom_id_bijective W).surjective r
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
  · obtain ⟨w, hw, rfl⟩ := exists_ofHom_eq_apply_eq h (q := ofHom (𝟙 _) u) (by simpa using huv)
    refine ⟨w, ofHom_id_inj.1 ?_, rfl⟩
    rw [← hw, ofHom_yoneda_map]
  · rintro ⟨w, rfl, rfl⟩
    rw [← ofHom_yoneda_map_comp, h.w, ofHom_yoneda_map_comp]

end ofHom

/-- A morphism `f : F ⟶ G` representable by schemes is surjective, meaning that its base changes to
schemes are, exactly when it is surjective on points (Stacks, Lemma 66.4.4 (03H5)). -/
theorem map_surjective_iff {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    Function.Surjective (map f) ↔ MorphismProperty.presheaf @Surjective f := by
  refine ⟨fun h ↦ MorphismProperty.relative_of_snd hf fun T g ↦ ⟨fun t ↦ ?_⟩, fun h p ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h (ofHom g t)
    obtain ⟨w, -, hw⟩ := exists_ofHom_eq_apply_eq (hf.isPullback g) hq
    exact ⟨w, hw⟩
  · obtain ⟨T, g, t, rfl⟩ := exists_ofHom_eq p
    have := h.property_snd g
    obtain ⟨w, rfl⟩ := (hf.snd g).surjective t
    exact ⟨ofHom (hf.fst g) w, by rw [map_ofHom, hf.w g, ofHom_yoneda_map_comp]⟩

/-- A morphism `a : h_U ⟶ F` whose base changes to schemes are surjective induces a surjective map
`U → |F|`. -/
theorem ofHom_surjective {a : yoneda.obj U ⟶ F} (ha : MorphismProperty.presheaf @Surjective a) :
    Function.Surjective (ofHom a) := by
  intro p
  obtain ⟨q, rfl⟩ := (map_surjective_iff ha.rep).2 ha p
  obtain ⟨u, rfl⟩ := (ofHom_id_bijective U).surjective q
  exact ⟨u, by simp⟩

end pointSet

/-- **An étale atlas is surjective on points** (Stacks, Lemma 66.4.4 (03H5)). -/
theorem EtaleAtlas.ofHom_surjective {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) : Function.Surjective (pointSet.ofHom a) :=
  pointSet.ofHom_surjective ha.surjective

end TauCeti.AlgebraicGeometry.Spaces
