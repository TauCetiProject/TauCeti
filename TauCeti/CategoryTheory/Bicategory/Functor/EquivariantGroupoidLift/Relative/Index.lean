/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Widesubcategory
public import TauCeti.CategoryTheory.Grothendieck.Basic

/-!
# The index category of a relative equivariant family

Let `A` be a category, for instance of coefficient algebras. A functor `Γ : A ⥤ Cat` gives for each
`R : A` a category of parameters (a gauge groupoid, say), and a functor `H : A ⥤ MonCat` gives a
monoid `H R` acting on the objects attached to these parameters (a loop group, say). This file
assembles the products `Γ R × SingleObj (H R)` into one category, the Grothendieck construction
`RelativeParameters Γ H`. An arrow from `(R, p)` to `(S, q)` is an arrow `u : R ⟶ S` together with
an arrow `u p ⟶ q` of `Γ S` and an element of `H S`.

Its arrows whose component in `Γ S` is an identity, up to the equality of the endpoints, form the
wide subcategory `PrescribedParameters Γ H`. It contains the elements of the monoids `H R`, included
by `monoidInclusion`, and the transport arrows `(R, p) ⟶ (S, u p)`, which form the natural
transformations `monoidInclusionBaseChange`. Transport arrows compose strictly, and each arrow is a
transport arrow followed by an element of a monoid, by
`prescribedTransport_comp_monoidInclusion_map`.
A pseudofunctor on it is therefore a family of categories with actions of the monoids `H R` and with
base change functors, but with no functors attached to the nontrivial arrows of `Γ R`. Such functors
are what a relative lift adds; see `TauCeti.RelativeEquivariantLift`.

## Main declarations

* `TauCeti.equivariantParameters`: the functor `R ↦ Γ R × SingleObj (H R)`;
* `TauCeti.RelativeParameters`: its Grothendieck construction;
* `TauCeti.monoidComponent`: the component of an arrow in the monoid, with its cocycle law
  `TauCeti.monoidComponent_comp`;
* `TauCeti.parameterTrivial`, `TauCeti.PrescribedParameters`: the arrows with trivial component in
  `Γ`, and the wide subcategory they form;
* `TauCeti.prescribedTransport`: the transport arrows of `PrescribedParameters Γ H`;
* `TauCeti.prescribedTransport_comp_monoidInclusion_map`: the factorization of its arrows;
* `TauCeti.monoidInclusion`, `TauCeti.monoidInclusionBaseChange`: the inclusion of `H R` at a
  parameter, and its compatibility with the arrows of `A`;
* `TauCeti.parameterInclusion`, `TauCeti.parameterInclusion_map_comp_prescribedTransport_hom`: the
  inclusion of `Γ R`, and its compatibility with the arrows of `A`;
* `TauCeti.relativeParametersPre`, `TauCeti.prescribedParametersPre`: the functors on the index
  categories induced by a functor `A' ⥤ A`.

## References

* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007), §1.3 and §10: categories attached to
  local parameters, with loop group actions and gauge equivalences.
-/

public section

universe u₂ v₁ u₁ v' u' v u

open CategoryTheory CategoryTheory.Prod

namespace TauCeti

variable {A : Type u} [Category.{v} A]

/-- The functor sending `R` to the product of the parameter category `Γ R` with the one-object
category of the monoid `H R`. An arrow `u` acts by `(g, a) ↦ (u g, u a)`. -/
-- The body is exposed: objects and arrows of the fibres of `RelativeParameters Γ H` are pairs only
-- after unfolding `obj`.
@[expose, simps]
def equivariantParameters (Γ : A ⥤ Cat.{v₁, u₁}) (H : A ⥤ MonCat.{u₂}) :
    A ⥤ Cat.{max v₁ u₂, u₁} where
  obj R := Cat.of (Γ.obj R × SingleObj (H.obj R))
  map u := ((Γ.map u).toFunctor.prod (H.map u).hom.toFunctor).toCatHom
  map_id R := by
    simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor, MonCat.hom_id,
      MonoidHom.id_toFunctor]
    -- A product of identity functors is the identity functor, by definition.
    rfl
  map_comp u v := by
    simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, MonCat.hom_comp,
      MonoidHom.comp_toFunctor]
    -- Products of functors commute with composition, by definition.
    rfl

variable (Γ : A ⥤ Cat.{v₁, u₁}) (H : A ⥤ MonCat.{u₂})

/-- The total index category of a relative equivariant family: its objects are triples of `R : A`, a
parameter in `Γ R` and the unique object of `SingleObj (H R)`. -/
abbrev RelativeParameters := Grothendieck (equivariantParameters Γ H)

variable {Γ H} in
/-- The projection of the fibre over `R` to the parameter category `Γ R`. -/
abbrev parameterProj (R : A) : (equivariantParameters Γ H).obj R ⥤ Γ.obj R :=
  CategoryTheory.Prod.fst (Γ.obj R) (SingleObj (H.obj R))

variable {Γ H} in
/-- The projections to the parameter categories commute with the arrows of `A`. -/
theorem parameterProj_map_equivariantParameters_map {R S : A} (u : R ⟶ S)
    {x y : (equivariantParameters Γ H).obj R} (f : x ⟶ y) :
    (parameterProj S).map (((equivariantParameters Γ H).map u).toFunctor.map f) =
      (Γ.map u).toFunctor.map ((parameterProj R).map f) :=
  rfl

variable {Γ H} in
/-- The projection of the fibre over `R` to the one-object category of the monoid `H R`. -/
abbrev monoidProj (R : A) : (equivariantParameters Γ H).obj R ⥤ SingleObj (H.obj R) :=
  CategoryTheory.Prod.snd (Γ.obj R) (SingleObj (H.obj R))

variable {Γ H} in
/-- The projections to the monoids commute with the arrows of `A`. -/
theorem monoidProj_map_equivariantParameters_map {R S : A} (u : R ⟶ S)
    {x y : (equivariantParameters Γ H).obj R} (f : x ⟶ y) :
    (monoidProj S).map (((equivariantParameters Γ H).map u).toFunctor.map f) =
      (H.map u).hom ((monoidProj R).map f) :=
  rfl

/-! ### The component in the monoid -/

section MonoidComponent

variable {Γ H}

/-- The component in the monoid `H S` of an arrow `(R, p) ⟶ (S, q)` of the total index category. -/
-- The body is exposed so that the components of the images of arrows under `relativeParametersPre`
-- unfold to those of the arrows.
@[expose] def monoidComponent {X Y : RelativeParameters Γ H} (φ : X ⟶ Y) : H.obj Y.base :=
  (monoidProj Y.base).map φ.fiber

theorem monoidComponent_def {X Y : RelativeParameters Γ H} (φ : X ⟶ Y) :
    monoidComponent φ = (monoidProj Y.base).map φ.fiber :=
  (rfl)

/-- The component in the monoid of an arrow given by its components in `A` and in the fibre. -/
@[simp]
theorem monoidComponent_mk {X Y : RelativeParameters Γ H} (u : X.base ⟶ Y.base)
    (f : ((equivariantParameters Γ H).map u).toFunctor.obj X.fiber ⟶ Y.fiber) :
    monoidComponent (⟨u, f⟩ : X ⟶ Y) = (monoidProj Y.base).map f :=
  monoidComponent_def _

/-- An equality of objects in a fibre has trivial component in the monoid. -/
@[simp]
theorem monoidProj_map_eqToHom {R : A} {x y : (equivariantParameters Γ H).obj R}
    (h : x = y) : (monoidProj R).map (eqToHom h) = (1 : H.obj R) := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, SingleObj.id_as_one]

@[simp]
theorem monoidComponent_id (X : RelativeParameters Γ H) : monoidComponent (𝟙 X) = 1 := by
  rw [monoidComponent_def, Grothendieck.id_fiber, monoidProj_map_eqToHom]

/-- The component of a composite is the product, in the order of a left action, of the component of
the second arrow with the image of the component of the first. -/
@[simp]
theorem monoidComponent_comp {X Y Z : RelativeParameters Γ H} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    monoidComponent (φ ≫ ψ) =
      monoidComponent ψ * (H.map ψ.base).hom (monoidComponent φ) := by
  simp only [monoidComponent_def, Grothendieck.comp_fiber, Functor.map_comp, SingleObj.comp_as_mul,
    monoidProj_map_equivariantParameters_map, monoidProj_map_eqToHom, mul_one]

/-- Transport arrows have trivial component in the monoid. -/
@[simp]
theorem monoidComponent_toTransportOfEq {X Y : RelativeParameters Γ H} (u : X.base ⟶ Y.base)
    (h : ((equivariantParameters Γ H).map u).toFunctor.obj X.fiber = Y.fiber) :
    monoidComponent (Grothendieck.toTransportOfEq u h) = 1 := by
  rw [Grothendieck.toTransportOfEq, monoidComponent_mk, monoidProj_map_eqToHom]

/-- An arrow of the fibre over `R` keeps its component in `H R`.

Not a simp lemma: `simp` first unfolds the image of `f`, by `Grothendieck.ι_map`. -/
theorem monoidComponent_ι_map {R : A} {x y : (equivariantParameters Γ H).obj R} (f : x ⟶ y) :
    monoidComponent ((Grothendieck.ι (equivariantParameters Γ H) R).map f) = f.2 := by
  rw [Grothendieck.ι_map]
  refine (monoidComponent_mk (X := ⟨R, x⟩) (Y := ⟨R, y⟩) _ _).trans ?_
  simp only [Functor.map_comp, SingleObj.comp_as_mul, monoidProj_map_eqToHom, mul_one]
  exact Prod.snd_map _ _ f

end MonoidComponent

/-- The arrows of `RelativeParameters Γ H` whose component in `Γ S` is an identity, up to the
equality of its endpoints. Their components in `A` and in the monoid `H S` are arbitrary. -/
def parameterTrivial : MorphismProperty (RelativeParameters Γ H) :=
  fun X Y φ ↦ ∃ h : (Γ.map φ.base).toFunctor.obj ((parameterProj _).obj X.fiber) =
    (parameterProj _).obj Y.fiber, (parameterProj _).map φ.fiber = eqToHom h

variable {Γ H} in
theorem parameterTrivial_iff {X Y : RelativeParameters Γ H} (φ : X ⟶ Y) :
    parameterTrivial Γ H φ ↔ ∃ h : (Γ.map φ.base).toFunctor.obj ((parameterProj _).obj X.fiber) =
      (parameterProj _).obj Y.fiber, (parameterProj _).map φ.fiber = eqToHom h :=
  Iff.rfl

instance : (parameterTrivial Γ H).IsMultiplicative where
  id_mem X := by
    refine ⟨by simp, ?_⟩
    rw [Grothendieck.id_fiber, eqToHom_map]
    -- Both sides are `eqToHom`s in `Γ X.base`; the source on the left is written through
    -- `equivariantParameters`, whose first component is `Γ` by definition.
    rfl
  comp_mem {X Y Z} φ ψ := by
    rintro ⟨h, hφ⟩ ⟨h', hψ⟩
    refine ⟨by rw [← h', ← h, Grothendieck.comp_base, Γ.map_comp, Cat.Hom.comp_toFunctor,
      Functor.comp_obj], ?_⟩
    rw [Grothendieck.comp_fiber, Functor.map_comp, Functor.map_comp,
      parameterProj_map_equivariantParameters_map, hφ, hψ, eqToHom_map]
    -- What remains is a composite of `eqToHom`s in `Γ Z.base`, with objects written through
    -- `equivariantParameters`, so the `eqToHom` lemmas are applied as terms.
    refine (congrArg (_ ≫ · ≫ _) (eqToHom_map (Γ.map ψ.base).toFunctor h)).trans ?_
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

variable {Γ H} in
/-- Transport arrows over the arrows of `A` have trivial component in `Γ`. -/
theorem parameterTrivial_toTransportOfEq {X Y : RelativeParameters Γ H} (u : X.base ⟶ Y.base)
    (h : ((equivariantParameters Γ H).map u).toFunctor.obj X.fiber = Y.fiber) :
    parameterTrivial Γ H (Grothendieck.toTransportOfEq u h) :=
  ⟨congrArg _root_.Prod.fst h, by
    rw [Grothendieck.toTransportOfEq_fiber]
    exact eqToHom_map (parameterProj Y.base) h⟩

variable {Γ H} in
/-- Elements of the monoid `H R` have trivial component in `Γ`. -/
theorem parameterTrivial_ι_map_id_mkHom (R : A) {p : Γ.obj R}
    (a : SingleObj.star (H.obj R) ⟶ SingleObj.star (H.obj R)) :
    parameterTrivial Γ H ((Grothendieck.ι (equivariantParameters Γ H) R).map (𝟙 p ×ₘ a)) := by
  refine ⟨congrArg (fun F ↦ F.toFunctor.obj p) (Γ.map_id R), ?_⟩
  -- The fibre component of `(ι _ R).map f` is `eqToHom _ ≫ f`, by definition, and the first
  -- component of `𝟙 p ×ₘ a` is `𝟙 p`. The objects are written through `equivariantParameters`, so
  -- the lemmas are applied as terms.
  refine ((parameterProj (H := H) R).map_comp (eqToHom _) (𝟙 p ×ₘ a)).trans ?_
  exact (Category.comp_id _).trans (eqToHom_map (parameterProj (H := H) R) _)

/-- The wide subcategory of `RelativeParameters Γ H` on the arrows with trivial component in `Γ`:
the index category of a family of categories with actions of the monoids `H R` and base change
along the arrows of `A`. -/
abbrev PrescribedParameters := WideSubcategory (parameterTrivial Γ H)

variable {Γ H}

/-- The one-object category of `H R`, included in the prescribed index category at the parameter
`p`. -/
-- The body is exposed so that `monoidInclusion_comp_wideSubcategoryInclusion` holds by definition,
-- which the types of the fibre comparisons of a relative lift use.
@[expose] def monoidInclusion (R : A) (p : Γ.obj R) :
    SingleObj (H.obj R) ⥤ PrescribedParameters Γ H :=
  letI K := Prod.sectR p (SingleObj (H.obj R)) ⋙ Grothendieck.ι (equivariantParameters Γ H) R
  { obj x := ⟨K.obj x⟩
    map a := ⟨K.map a, parameterTrivial_ι_map_id_mkHom R a⟩
    map_id x := WideSubcategory.hom_ext _ (K.map_id x)
    map_comp a b := WideSubcategory.hom_ext _ (K.map_comp a b) }

@[simp]
theorem monoidInclusion_obj (R : A) (p : Γ.obj R) (x : SingleObj (H.obj R)) :
    (monoidInclusion (H := H) R p).obj x =
      ⟨(Grothendieck.ι (equivariantParameters Γ H) R).obj (p, x)⟩ :=
  rfl

@[simp]
theorem monoidInclusion_map_hom (R : A) (p : Γ.obj R) {x y : SingleObj (H.obj R)} (a : x ⟶ y) :
    ((monoidInclusion (H := H) R p).map a).hom =
      (Grothendieck.ι (equivariantParameters Γ H) R).map (𝟙 p ×ₘ a) :=
  rfl

/-- The element `a : H R`, as an arrow of the index category, has component `a` in the monoid.

Not a simp lemma: `simp` first rewrites the arrow, by `TauCeti.monoidInclusion_map_hom`. -/
theorem monoidComponent_monoidInclusion_map_hom (R : A) (p : Γ.obj R) {x y : SingleObj (H.obj R)}
    (a : x ⟶ y) : monoidComponent ((monoidInclusion (H := H) R p).map a).hom = a :=
  -- The arrow `𝟙 p ×ₘ a` is an arrow of `equivariantParameters` only after unfolding, so the lemmas
  -- are applied as terms.
  (congrArg monoidComponent (monoidInclusion_map_hom R p a)).trans (monoidComponent_ι_map _)

/-- In the total index category, `monoidInclusion R p` is the inclusion of `{p} × SingleObj (H R)`
in the fibre over `R`. -/
theorem monoidInclusion_comp_wideSubcategoryInclusion (R : A) (p : Γ.obj R) :
    monoidInclusion (H := H) R p ⋙ wideSubcategoryInclusion _ =
      Prod.sectR p (SingleObj (H.obj R)) ⋙ Grothendieck.ι (equivariantParameters Γ H) R :=
  rfl

/-- The transport arrow from `(R, p)` to `(S, q)` over `u : R ⟶ S`, for `u p = q`, as an arrow of
the prescribed index category. -/
-- The body is exposed so that the image of a transport arrow under `prescribedParametersPre K`
-- unfolds to the transport arrow over the image of `u`.
@[expose] def prescribedTransport {R S : A} (u : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S}
    (h : (Γ.map u).toFunctor.obj p = q) :
    (monoidInclusion (H := H) R p).obj (SingleObj.star _) ⟶
      (monoidInclusion S q).obj (SingleObj.star _) :=
  ⟨Grothendieck.toTransportOfEq u (congrArg (·, SingleObj.star (H.obj S)) h),
    parameterTrivial_toTransportOfEq ..⟩

@[simp]
theorem prescribedTransport_hom {R S : A} (u : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S}
    (h : (Γ.map u).toFunctor.obj p = q) :
    (prescribedTransport (H := H) u h).hom =
      Grothendieck.toTransportOfEq u (congrArg (·, SingleObj.star (H.obj S)) h) :=
  (rfl)

@[simp]
theorem prescribedTransport_id {R : A} {p : Γ.obj R} (h : (Γ.map (𝟙 R)).toFunctor.obj p = p) :
    prescribedTransport (H := H) (𝟙 R) h = 𝟙 _ :=
  WideSubcategory.hom_ext _ (Grothendieck.toTransportOfEq_id _)

@[reassoc (attr := simp)]
theorem prescribedTransport_comp_prescribedTransport {R S T : A} (u : R ⟶ S) (v : S ⟶ T)
    {p : Γ.obj R} {q : Γ.obj S} {r : Γ.obj T} (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map v).toFunctor.obj q = r) :
    prescribedTransport (H := H) u h ≫ prescribedTransport v h' =
      prescribedTransport (u ≫ v) (by simp [h, h']) :=
  WideSubcategory.hom_ext _ (Grothendieck.toTransportOfEq_comp_toTransportOfEq ..)

/-- **Factorization of the prescribed arrows.** Every arrow `φ` of the prescribed index category is
the transport arrow over its component in `A`, followed by its component in the monoid. -/
theorem prescribedTransport_comp_monoidInclusion_map {X Y : PrescribedParameters Γ H} (φ : X ⟶ Y)
    (h : (Γ.map φ.hom.base).toFunctor.obj X.obj.fiber.1 = Y.obj.fiber.1) :
    prescribedTransport φ.hom.base h ≫
      (monoidInclusion Y.obj.base Y.obj.fiber.1).map φ.hom.fiber.2 = φ := by
  obtain ⟨_, hφ⟩ := φ.property
  refine WideSubcategory.hom_ext _ ((Grothendieck.toTransportOfEq_comp_ι_map _ _ _).trans
    (Grothendieck.ext _ _ rfl ((Category.id_comp _).trans (Prod.hom_ext ?_ ?_))))
  -- Composition in a product is componentwise, by definition: the components on the left are
  -- `eqToHom _ ≫ 𝟙 _` and `eqToHom _ ≫ φ.hom.fiber.2`.
  · exact (Category.comp_id _).trans ((eqToHom_fst _).trans hφ.symm)
  · exact (congrArg (· ≫ φ.hom.fiber.2)
      (eqToHom_snd (congrArg (·, SingleObj.star (H.obj Y.obj.base)) h))).trans (Category.id_comp _)

/-- The transport arrows are natural for the monoids: an element `a : H R` followed by the transport
arrow over `u` is the transport arrow followed by `u a : H S`. -/
-- The body is exposed so that the components unfold to `prescribedTransport`.
@[expose, simps] def monoidInclusionBaseChange {R S : A} (u : R ⟶ S) (p : Γ.obj R) (q : Γ.obj S)
    (h : (Γ.map u).toFunctor.obj p = q) :
    monoidInclusion (H := H) R p ⟶ (H.map u).hom.toFunctor ⋙ monoidInclusion S q where
  app _ := prescribedTransport u h
  naturality a b f := WideSubcategory.hom_ext _ (by
    subst h
    rw [WideSubcategory.comp_def, WideSubcategory.comp_def, prescribedTransport_hom]
    -- The components of `ιNatTrans u` are the arrows `toTransportOfEq u rfl`, by
    -- `toTransportOfEq_rfl`, and `monoidInclusion` is `ι` on the arrows `𝟙 p ×ₘ f`, by definition.
    exact ((Grothendieck.ιNatTrans (F := equivariantParameters Γ H) u).naturality
      (𝟙 p ×ₘ f)).trans (congrArg₂ (· ≫ ·) rfl
        (congrArg (Grothendieck.ι (equivariantParameters Γ H) S).map
          (Prod.hom_ext ((Γ.map u).toFunctor.map_id p) rfl))))

/-- The naturality of the transport arrows for the monoids, at an element `a : H R`. -/
theorem monoidInclusion_map_comp_prescribedTransport {R S : A} (u : R ⟶ S) {p : Γ.obj R}
    {q : Γ.obj S} (h : (Γ.map u).toFunctor.obj p = q) (a : H.obj R) :
    (monoidInclusion R p).map (X := SingleObj.star _) (Y := SingleObj.star _) a ≫
        prescribedTransport u h =
      prescribedTransport u h ≫ (monoidInclusion S q).map (X := SingleObj.star _)
        (Y := SingleObj.star _) ((H.map u).hom a) :=
  (monoidInclusionBaseChange u p q h).naturality a

/-- The parameter category `Γ R`, included in the total index category by the arrows with
trivial component in `H R`. -/
-- The body is exposed so that the transport functors of the lift over `R` unfold to values of the
-- total pseudofunctor of a relative lift along this inclusion.
@[expose] def parameterInclusion (R : A) : Γ.obj R ⥤ RelativeParameters Γ H :=
  Prod.sectL (Γ.obj R) (SingleObj.star (H.obj R)) ⋙ Grothendieck.ι (equivariantParameters Γ H) R

@[simp]
theorem parameterInclusion_obj (R : A) (p : Γ.obj R) :
    (parameterInclusion (H := H) R).obj p =
      (Grothendieck.ι (equivariantParameters Γ H) R).obj (p, SingleObj.star (H.obj R)) :=
  rfl

@[simp]
theorem parameterInclusion_map (R : A) {p q : Γ.obj R} (g : p ⟶ q) :
    (parameterInclusion (H := H) R).map g =
      (Grothendieck.ι (equivariantParameters Γ H) R).map
        (g ×ₘ 𝟙 (SingleObj.star (H.obj R))) :=
  rfl

/-- Arrows of the parameter category `Γ R` have trivial component in the monoid.

Not a simp lemma: `simp` first rewrites the arrow, by `TauCeti.parameterInclusion_map`. -/
theorem monoidComponent_parameterInclusion_map (R : A) {p q : Γ.obj R} (g : p ⟶ q) :
    monoidComponent ((parameterInclusion (H := H) R).map g) = 1 :=
  -- As above, the lemmas are applied as terms.
  (congrArg monoidComponent (parameterInclusion_map R g)).trans
    ((monoidComponent_ι_map _).trans (SingleObj.id_as_one _ _))

/-- The transport arrows are natural for the parameter categories: an arrow `g` of `Γ R` followed by
the transport arrow over `u` is the transport arrow followed by `g'`, if `u g` agrees with `g'` up
to the equalities of the endpoints. -/
theorem parameterInclusion_map_comp_prescribedTransport_hom {R S : A} (u : R ⟶ S) {p p' : Γ.obj R}
    {q q' : Γ.obj S} (h : (Γ.map u).toFunctor.obj p = q) (h' : (Γ.map u).toFunctor.obj p' = q')
    (g : p ⟶ p') (g' : q ⟶ q')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g') :
    (parameterInclusion (H := H) R).map g ≫ (prescribedTransport u h').hom =
      (prescribedTransport u h).hom ≫ (parameterInclusion S).map g' := by
  subst h h'
  obtain rfl : (Γ.map u).toFunctor.map g = g' := by simpa using hg
  rw [prescribedTransport_hom, prescribedTransport_hom]
  -- As above, and `parameterInclusion` is `ι` on the arrows `g ×ₘ 𝟙 _`, by definition.
  exact ((Grothendieck.ιNatTrans (F := equivariantParameters Γ H) u).naturality
      (g ×ₘ 𝟙 (SingleObj.star (H.obj R)))).trans
    (congrArg₂ (· ≫ ·) rfl (congrArg (Grothendieck.ι (equivariantParameters Γ H) S).map
      (Prod.hom_ext rfl ((H.map u).hom.toFunctor.map_id _))))

/-! ### Functors of coefficient categories -/

section Pre

variable {A' : Type u'} [Category.{v'} A'] (K : A' ⥤ A)

/-- The functor of total index categories induced by a functor `K` of coefficient categories. -/
-- The body is exposed so that the objects of the pulled back pseudofunctors unfold.
@[expose] def relativeParametersPre :
    RelativeParameters (K ⋙ Γ) (K ⋙ H) ⥤ RelativeParameters Γ H :=
  Grothendieck.pre (equivariantParameters Γ H) K

@[simp]
theorem relativeParametersPre_obj (X : RelativeParameters (K ⋙ Γ) (K ⋙ H)) :
    (relativeParametersPre (Γ := Γ) (H := H) K).obj X = ⟨K.obj X.base, X.fiber⟩ :=
  rfl

@[simp]
theorem relativeParametersPre_map {X Y : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y) :
    (relativeParametersPre (Γ := Γ) (H := H) K).map φ = ⟨K.map φ.base, φ.fiber⟩ :=
  rfl

/-- The functor induced by `K` preserves the components in the monoids.

Not a simp lemma: `simp` first rewrites the arrow, by `TauCeti.relativeParametersPre_map`. -/
theorem monoidComponent_relativeParametersPre_map {X Y : RelativeParameters (K ⋙ Γ) (K ⋙ H)}
    (φ : X ⟶ Y) : monoidComponent ((relativeParametersPre K).map φ) = monoidComponent φ := by
  rw [relativeParametersPre_map, monoidComponent_def, monoidComponent_def]
  -- The fibre of `equivariantParameters (K ⋙ Γ) (K ⋙ H)` over `R` is that of
  -- `equivariantParameters Γ H` over `K.obj R`, by definition.
  rfl

/-- The functor induced by `K` preserves the arrows with trivial component in the parameter
categories. -/
theorem parameterTrivial_relativeParametersPre_map {X Y : RelativeParameters (K ⋙ Γ) (K ⋙ H)}
    {φ : X ⟶ Y} (hφ : parameterTrivial (K ⋙ Γ) (K ⋙ H) φ) :
    parameterTrivial Γ H ((relativeParametersPre K).map φ) := by
  rw [parameterTrivial_iff] at hφ ⊢
  -- `relativeParametersPre K` keeps the fibre component of `φ`, and `(K ⋙ Γ).map φ.base` is
  -- `Γ.map (K.map φ.base)` by definition, so the two conditions are the same.
  exact hφ

/-- The functor of prescribed index categories induced by a functor `K` of coefficient
categories. -/
-- The body is exposed so that the objects of the pulled back pseudofunctors unfold.
@[expose] def prescribedParametersPre :
    PrescribedParameters (K ⋙ Γ) (K ⋙ H) ⥤ PrescribedParameters Γ H where
  obj X := ⟨(relativeParametersPre K).obj X.obj⟩
  map φ := ⟨(relativeParametersPre K).map φ.hom,
    parameterTrivial_relativeParametersPre_map K φ.property⟩
  map_id X := WideSubcategory.hom_ext _ ((relativeParametersPre K).map_id X.obj)
  map_comp φ ψ := WideSubcategory.hom_ext _ ((relativeParametersPre K).map_comp φ.hom ψ.hom)

@[simp]
theorem prescribedParametersPre_obj (X : PrescribedParameters (K ⋙ Γ) (K ⋙ H)) :
    (prescribedParametersPre (Γ := Γ) (H := H) K).obj X = ⟨(relativeParametersPre K).obj X.obj⟩ :=
  rfl

@[simp]
theorem prescribedParametersPre_map_hom {X Y : PrescribedParameters (K ⋙ Γ) (K ⋙ H)}
    (φ : X ⟶ Y) :
    ((prescribedParametersPre (Γ := Γ) (H := H) K).map φ).hom =
      (relativeParametersPre K).map φ.hom :=
  rfl

/-- The two induced functors agree on the prescribed arrows. -/
theorem prescribedParametersPre_comp_wideSubcategoryInclusion :
    prescribedParametersPre (Γ := Γ) (H := H) K ⋙ wideSubcategoryInclusion _ =
      wideSubcategoryInclusion _ ⋙ relativeParametersPre K :=
  rfl

/-- The functor induced by `K` sends the transport arrow over `u` to that over `K u`. -/
@[simp]
theorem prescribedParametersPre_map_prescribedTransport {R S : A'} (u : R ⟶ S)
    {p : Γ.obj (K.obj R)} {q : Γ.obj (K.obj S)}
    (h : (Γ.map (K.map u)).toFunctor.obj p = q) :
    (prescribedParametersPre K).map (prescribedTransport (Γ := K ⋙ Γ) (H := K ⋙ H) u h) =
      prescribedTransport (Γ := Γ) (H := H) (K.map u) h :=
  -- Both arrows are the pair of `K.map u` and an `eqToHom` in the fibre.
  (rfl)

/-- The functor induced by `K` sends the inclusion of the parameter category over `R : A'` to that
of the parameter category over `K R`. -/
theorem relativeParametersPre_map_parameterInclusion_map (R : A') {p q : Γ.obj (K.obj R)}
    (g : p ⟶ q) :
    (relativeParametersPre K).map
        ((parameterInclusion (Γ := K ⋙ Γ) (H := K ⋙ H) R).map g) =
      (parameterInclusion (Γ := Γ) (H := H) (K.obj R)).map g :=
  -- The base components are `K.map (𝟙 R)` and `𝟙 (K.obj R)`, and the fibre components are `g`
  -- preceded by `eqToHom`s.
  Grothendieck.ext _ _ (K.map_id R) (eqToHom_trans_assoc _ _ _)

end Pre

end TauCeti
