/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GroupLaw
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GroupLaw
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-!
# Base change of points of an elliptic curve

Let `E` be an elliptic curve over a scheme `S` and `E'` an elliptic curve over a scheme `S'`, and
let `g : E' ⟶ E` be a morphism lying over `f : S' ⟶ S` such that the square formed by `g`, `f` and
the two structure morphisms is a pullback square, and carrying the zero section of `E'` to that of
`E`. Every `S`-point `P` of `E` then has a base change `P'`, the unique `S'`-point of `E'` with
`P' ≫ g = f ≫ P`. This file shows that base change of points is a homomorphism for the group laws
on points (`EllipticCurveGeom.pointsPullback`), that it is functorial in the pullback square, and
that it is compatible with the ideal sheaves of sections: the divisor `[P']` on `E'` is the inverse
image of the divisor `[P]` on `E` (`EllipticCurveGeom.ker_pointsPullback_left`). This is what makes
level structures defined through divisors of points, such as points of exact order `N`, pull back
along base change; closed subgroup schemes are treated in
`TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.ClosedSubgroup.Basic`.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback hg h0`: base change of `S`-points of
  `E` to `S'`-points of `E'`, as a group homomorphism.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsBaseChangeEquiv hg h0`: the group
  equivalence between points of `E'` and points of `E` valued in `S'`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.closedSubschemePointsEquiv hg h0 J hp`: the points
  of `E'` with a property which cuts out the closed subscheme `V(J)` of `E` are the morphisms
  `S' ⟶ V(J)` over `S`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.universalPoint E`: the diagonal section of
  `E ×_S E`, as a point of the base change of `E` to `E`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.toBaseChangeSelf hg P'`: the morphism from `E'` to
  the base change of `E` to `E`, lying over the morphism `S' ⟶ E` given by an `S'`-point `P'`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.mul_left_comp_of_isPullback`: `g` carries the sum
  of two points of `E'`, with values in any scheme over `S'`, to the sum of their images in `E`;
  `mul_left_comp_eq_of_isPullback` states this with the group law on points of `E`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_left_comp`: the base change `P'` of
  `P` satisfies `P' ≫ g = f ≫ P`, and `eq_pointsPullback_iff` characterises it by this property.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_id` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_comp`: base change of points along
  the identity square is the identity, and along a pasted square it is the composite;
  `pointsPullback_baseChangeMap_comp` is the case of the squares given by `baseChangeMap`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_universalPoint`: every point of
  every base change of `E` is the base change of the universal point, along the pullback square
  `isPullback_toBaseChangeSelf`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_zero_of_isPullback`: the zero section of
  `E'` is the base change of the zero section of `E`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.left_apply_eq_zero_iff_of_isPullback`: an
  `S'`-point of `E'` meets the zero section at `s'` exactly when its image in `E` meets the zero
  section of `E` there; in particular (`pointsPullback_left_apply_eq_zero_iff`) the base change
  `P'` of `P` meets the zero section at a point `s'` of `S'` exactly when `P` meets the zero
  section at `f s'`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.pow_eq_one_iff_of_isPullback` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.pow_left_apply_eq_zero_iff_of_isPullback`:
  compatible sections have multiples vanishing along the same base maps and base points.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.ker_pointsPullback_left`: the ideal sheaf of `P'`
  is the inverse image of the ideal sheaf of `P` along `g`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.1 and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S S' : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
  {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
  (h0 : E'.zero ≫ g = f ≫ E.zero)

/-- An `S`-point of an elliptic curve over `S` is a section of its structure morphism. -/
@[reassoc (attr := simp)]
theorem left_comp_structureMap {T : Scheme.{u}} {C : EllipticCurveGeom T}
    (P : 𝟙_ (Over T) ⟶ Over.mk C.structureMap) : P.left ≫ C.structureMap = 𝟙 T := by
  simpa using Over.w P

include hg h0 in
/-- **Base change carries sums of points to sums of points.** For points `x` and `y` of `E'` with
values in a scheme `Z` over `S'`, the composite of their sum with `g` is the sum, under the
addition morphism of `E`, of the composites of `x` and `y` with `g`. -/
theorem mul_left_comp_of_isPullback {Z : Over S'} (x y : Z ⟶ Over.mk E'.structureMap) :
    (x * y).left ≫ g = pullback.lift (x.left ≫ g) (y.left ≫ g)
      (by have hx := Over.w x; have hy := Over.w y; dsimp at hx hy
          simp [hg.w, reassoc_of% hx, reassoc_of% hy]) ≫ E.addition :=
  Over.mul_left_comp_of_mul_left_comp (G := Over.mk E.structureMap)
    (G' := Over.mk E'.structureMap) hg.w
    (by simpa only [mul_left, Over.mk_hom] using addition_comp_of_isPullback hg h0) x y

include hg h0 in
/-- **Base change carries sums of points to sums of points**, in terms of the group law on points
of `E`. If points `x` and `y` of `E'` with values in a scheme `Z` over `S'` lie over points `x₀`
and `y₀` of `E` with values in `Z`, viewed as a scheme over `S`, then the sum of `x` and `y` lies
over the sum of `x₀` and `y₀`. The structure map `f'` of `Z` over `S` is identified with
`Z.hom ≫ f` by `e`. -/
theorem mul_left_comp_eq_of_isPullback {Z : Over S'} {x y : Z ⟶ Over.mk E'.structureMap}
    {f' : Z.left ⟶ S} (e : Z.hom ≫ f = f')
    {x₀ y₀ : Over.mk f' ⟶ Over.mk E.structureMap} (hx : x.left ≫ g = x₀.left)
    (hy : y.left ≫ g = y₀.left) : (x * y).left ≫ g = (x₀ * y₀).left := by
  subst f'
  rw [mul_left_comp_of_isPullback hg h0, hom_mul_left]
  congr 1
  apply pullback.hom_ext <;> simp [hx, hy]

/-- **Base change of points of an elliptic curve.** For a morphism `g : E' ⟶ E` of elliptic curves
lying over `f : S' ⟶ S`, forming a pullback square with the structure morphisms and carrying the
zero section of `E'` to that of `E`, the base change of an `S`-point `P` of `E` is the unique
`S'`-point `P'` of `E'` with `P' ≫ g = f ≫ P` (`eq_pointsPullback_iff`). Base change of points is
a homomorphism for the group laws on points. -/
noncomputable def pointsPullback :
    (𝟙_ (Over S) ⟶ Over.mk E.structureMap) →* (𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :=
  Over.sectionsPullback (G := Over.mk E.structureMap) (G' := Over.mk E'.structureMap) hg
    (by simpa only [mul_left, Over.mk_hom] using addition_comp_of_isPullback hg h0)

/-- Points of a base change are the points of the original elliptic curve valued in the
new base. Composition with the pullback projection gives an equivalence of groups. -/
noncomputable def pointsBaseChangeEquiv :
    (𝟙_ (Over S') ⟶ Over.mk E'.structureMap) ≃*
      (Over.mk f ⟶ Over.mk E.structureMap) where
  toFun P := Over.homMk (P.left ≫ g) (by simp [Category.assoc, hg.w])
  invFun Q := Over.homMk (hg.lift Q.left (𝟙 S') (by simpa using Over.w Q)) (by simp)
  left_inv P := Over.hom_ext_of_isPullback (G := Over.mk E.structureMap)
    (G' := Over.mk E'.structureMap) hg (by simp)
  right_inv Q := by ext1; simp
  map_mul' P Q := by
    ext1
    exact mul_left_comp_eq_of_isPullback hg h0 (Category.id_comp f) rfl rfl

/-- The underlying morphism of the point corresponding to a base-changed point is its
composite with the pullback projection. -/
@[simp]
theorem pointsBaseChangeEquiv_left (P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    (pointsBaseChangeEquiv hg h0 P).left = P.left ≫ g := by
  rfl

/-- The `S'`-point of `E'` given by a point `x` of `E` with values in `S'` is the unique section
`P` of `E'` with `P ≫ g = x`. -/
@[reassoc (attr := simp)]
theorem pointsBaseChangeEquiv_symm_apply_left_comp (x : Over.mk f ⟶ Over.mk E.structureMap) :
    ((pointsBaseChangeEquiv hg h0).symm x).left ≫ g = x.left :=
  hg.lift_fst _ _ _

variable (E) in
/-- The closed subscheme `V(J)` of `E`, as a scheme over `S`. -/
noncomputable abbrev closedSubschemeOver (J : E.carrier.IdealSheafData) : Over S :=
  Over.mk (J.subschemeι ≫ E.structureMap)

variable (E) in
/-- The inclusion of the closed subscheme `V(J)` in `E`, as a morphism over `S`. -/
noncomputable def closedSubschemeι (J : E.carrier.IdealSheafData) :
    E.closedSubschemeOver J ⟶ Over.mk E.structureMap :=
  Over.homMk J.subschemeι

/-- The morphism of schemes underlying `closedSubschemeι` is the inclusion of `V(J)`. -/
@[simp]
theorem closedSubschemeι_left (J : E.carrier.IdealSheafData) :
    (E.closedSubschemeι J).left = J.subschemeι :=
  (rfl)

/-- The inclusion of `V(J)` in `E` is a closed immersion. -/
instance isClosedImmersion_closedSubschemeι_left (J : E.carrier.IdealSheafData) :
    IsClosedImmersion (E.closedSubschemeι J).left := by
  rw [closedSubschemeι_left]
  infer_instance

/-- The inclusion of `V(J)` in `E` is a monomorphism. -/
instance mono_closedSubschemeι (J : E.carrier.IdealSheafData) : Mono (E.closedSubschemeι J) :=
  Over.mono_of_mono_left _

/-- **Points of a base change in a closed subscheme.** Let `J` be an ideal sheaf on `E`, and let `p`
be a property of the `S'`-points of `E'` which holds for a point `P` exactly when `P ≫ g` factors
through the closed subscheme `V(J)` of `E`. Then the points with the property `p` are the morphisms
`S' ⟶ V(J)` over `S`: a point `P` corresponds to the morphism whose image in `E` is `P ≫ g`
(`closedSubschemePointsEquiv_apply_left_comp`). -/
noncomputable def closedSubschemePointsEquiv (J : E.carrier.IdealSheafData)
    {p : (𝟙_ (Over S') ⟶ Over.mk E'.structureMap) → Prop}
    (hp : ∀ P, p P ↔ J ≤ (P.left ≫ g).ker) :
    {P // p P} ≃ (Over.mk f ⟶ E.closedSubschemeOver J) where
  toFun P := closedImmersionOverLift (E.closedSubschemeι J)
      (pointsBaseChangeEquiv hg h0 P.val) <| by
    rw [closedSubschemeι_left, Scheme.IdealSheafData.ker_subschemeι, pointsBaseChangeEquiv_left]
    exact (hp P.val).mp P.property
  invFun y := ⟨(pointsBaseChangeEquiv hg h0).symm (y ≫ E.closedSubschemeι J), by
    rw [hp, pointsBaseChangeEquiv_symm_apply_left_comp]
    -- the image of `y` in `E` factors through the closed subscheme
    exact (Scheme.IdealSheafData.ker_subschemeι _).symm.le.trans (y.left.le_ker_comp _)⟩
  left_inv P := by simp
  right_inv y := (cancel_mono (E.closedSubschemeι J)).mp (by simp)

/-- The morphism to the closed subscheme attached to a point `P`, followed by the inclusion in `E`,
is `P ≫ g`. -/
@[reassoc (attr := simp)]
theorem closedSubschemePointsEquiv_apply_left_comp (J : E.carrier.IdealSheafData)
    {p : (𝟙_ (Over S') ⟶ Over.mk E'.structureMap) → Prop}
    (hp : ∀ P, p P ↔ J ≤ (P.left ≫ g).ker) (P : {P // p P}) :
    (closedSubschemePointsEquiv hg h0 J hp P).left ≫ J.subschemeι = P.val.left ≫ g := by
  simp [closedSubschemePointsEquiv]

/-- The point attached to a morphism `y` to the closed subscheme lies over the image of `y` in
`E`. -/
@[reassoc (attr := simp)]
theorem closedSubschemePointsEquiv_symm_apply_left_comp (J : E.carrier.IdealSheafData)
    {p : (𝟙_ (Over S') ⟶ Over.mk E'.structureMap) → Prop}
    (hp : ∀ P, p P ↔ J ≤ (P.left ≫ g).ker) (y : Over.mk f ⟶ E.closedSubschemeOver J) :
    ((closedSubschemePointsEquiv hg h0 J hp).symm y).val.left ≫ g = y.left ≫ J.subschemeι :=
  pointsBaseChangeEquiv_symm_apply_left_comp hg h0 _

/-- The base change `P'` of a point `P` satisfies `P' ≫ g = f ≫ P`. -/
@[reassoc (attr := simp)]
theorem pointsPullback_left_comp (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    (pointsPullback hg h0 P).left ≫ g = f ≫ P.left :=
  Over.sectionsPullback_left_comp hg _ P

/-- **The characterising property of the base change of a point**: an `S'`-point `Q` of `E'` is
the base change of the `S`-point `P` of `E` exactly when `Q ≫ g = f ≫ P`. -/
theorem eq_pointsPullback_iff {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    {Q : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap} :
    Q = pointsPullback hg h0 P ↔ Q.left ≫ g = f ≫ P.left :=
  Over.eq_sectionsPullback_iff hg _

/-- **Base change of points along the identity square** is the identity. -/
@[simp]
theorem pointsPullback_id (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    pointsPullback (.id_horiz E.structureMap) (by simp) P = P :=
  Over.sectionsPullback_id P

/-- **Base change of points is functorial**: base change of points along a pasted pullback square
is the composite of the base changes along the two squares. -/
theorem pointsPullback_comp {S'' : Scheme.{u}} {E'' : EllipticCurveGeom S''}
    {g' : E''.carrier ⟶ E'.carrier} {f' : S'' ⟶ S'}
    (hg' : IsPullback g' E''.structureMap E'.structureMap f') (h0' : E''.zero ≫ g' = f' ≫ E'.zero)
    (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    pointsPullback (hg'.paste_horiz hg) (by simp [reassoc_of% h0', h0]) P =
      pointsPullback hg' h0' (pointsPullback hg h0 P) :=
  Over.sectionsPullback_comp (G := Over.mk E.structureMap) (G' := Over.mk E'.structureMap)
    (G'' := Over.mk E''.structureMap) hg _ hg' _ P

/-- **Base change of points along the canonical maps between base changes is functorial**: for
morphisms `l : T₃ ⟶ T₂` and `k : T₂ ⟶ T₁` over `S`, base changing a `T₁`-point of `E_{T₁}` along
`E.baseChangeMap k` and then along `E.baseChangeMap l` is its base change along
`E.baseChangeMap (l ≫ k)`. -/
theorem pointsPullback_baseChangeMap_comp {T₁ T₂ T₃ : Scheme.{u}} {t₁ : T₁ ⟶ S} {t₂ : T₂ ⟶ S}
    {t₃ : T₃ ⟶ S} (k : T₂ ⟶ T₁) (hk : k ≫ t₁ = t₂) (l : T₃ ⟶ T₂) (hl : l ≫ t₂ = t₃)
    {m : T₃ ⟶ T₁} (hlk : l ≫ k = m) (Q : 𝟙_ (Over T₁) ⟶ Over.mk (E.baseChange t₁).structureMap) :
    pointsPullback (E.isPullback_baseChangeMap m (by rw [← hlk, Category.assoc, hk, hl]))
        (E.zero_baseChangeMap _ _) Q =
      pointsPullback (E.isPullback_baseChangeMap l hl) (E.zero_baseChangeMap _ _)
        (pointsPullback (E.isPullback_baseChangeMap k hk) (E.zero_baseChangeMap _ _) Q) := by
  subst hlk
  rw [eq_comm, eq_pointsPullback_iff, ← E.baseChangeMap_comp k hk l hl,
    pointsPullback_left_comp_assoc, pointsPullback_left_comp, Category.assoc]

variable (E) in
/-- The **universal point** of `E`: the diagonal section of `E ×_S E`, viewed as a point of the
base change of `E` to `E` itself. Every point of every base change of `E` is a base change of it,
along the morphism to `E` that the point defines (`pointsPullback_universalPoint`). -/
noncomputable def universalPoint :
    𝟙_ (Over E.carrier) ⟶ Over.mk (E.baseChange E.structureMap).structureMap :=
  Over.homMk ((E.isPullback_baseChange E.structureMap).lift (𝟙 _) (𝟙 _) (by simp)) (by simp)

/-- The universal point composed with the projection to `E` is the identity. -/
@[reassoc (attr := simp)]
theorem universalPoint_left_baseChangeIso_hom_fst :
    (E.universalPoint).left ≫ (E.baseChangeIso E.structureMap).hom ≫
      pullback.fst E.structureMap E.structureMap = 𝟙 E.carrier :=
  (E.isPullback_baseChange E.structureMap).lift_fst _ _ _

/-- The morphism from a base change `E'` of `E` to the base change of `E` to `E` itself, lying over
the morphism `S' ⟶ E` given by an `S'`-point `P'` of `E'`. -/
noncomputable def toBaseChangeSelf (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    E'.carrier ⟶ (E.baseChange E.structureMap).carrier :=
  (E.isPullback_baseChange E.structureMap).lift g (E'.structureMap ≫ P'.left ≫ g)
    (by simp [hg.w])

/-- `toBaseChangeSelf` composed with the projection to `E` is `g`. -/
theorem toBaseChangeSelf_fst (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    toBaseChangeSelf hg P' ≫ (E.baseChangeIso E.structureMap).hom ≫
      pullback.fst E.structureMap E.structureMap = g :=
  (E.isPullback_baseChange E.structureMap).lift_fst _ _ _

/-- The inverse image in `E'` of a closed subscheme of `E` is the inverse image along
`toBaseChangeSelf` of its inverse image in the base change of `E` to `E`. -/
theorem comap_toBaseChangeSelf_comap (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap)
    (I : E.carrier.IdealSheafData) :
    (I.comap ((E.baseChangeIso E.structureMap).hom ≫ pullback.fst _ _)).comap
      (toBaseChangeSelf hg P') = I.comap g := by
  rw [← Scheme.IdealSheafData.comap_comp, toBaseChangeSelf_fst]

/-- `toBaseChangeSelf` lies over the morphism `S' ⟶ E` given by the point `P'`. -/
theorem toBaseChangeSelf_structureMap (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    toBaseChangeSelf hg P' ≫ (E.baseChange E.structureMap).structureMap =
      E'.structureMap ≫ P'.left ≫ g :=
  (E.isPullback_baseChange E.structureMap).lift_snd _ _ _

/-- `E'` is the base change of the base change of `E` to `E` along the morphism `S' ⟶ E` given by
an `S'`-point `P'` of `E'`, via `toBaseChangeSelf`. -/
theorem isPullback_toBaseChangeSelf (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    IsPullback (toBaseChangeSelf hg P') E'.structureMap (E.baseChange E.structureMap).structureMap
      (P'.left ≫ g) := by
  -- paste with the pullback square of `E ×_S E ⟶ E` over `E ⟶ S` to recover `hg`
  refine .of_right (h₁₂ := (E.baseChangeIso E.structureMap).hom ≫ pullback.fst _ _) ?_
    (toBaseChangeSelf_structureMap hg P') (E.isPullback_baseChange E.structureMap)
  have hw : (P'.left ≫ g) ≫ E.structureMap = f := by simp [hg.w]
  rwa [toBaseChangeSelf_fst, hw]

include h0 in
/-- `toBaseChangeSelf` carries the zero section of `E'` to that of the base change of `E` to `E`. -/
theorem zero_toBaseChangeSelf (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    E'.zero ≫ toBaseChangeSelf hg P' = (P'.left ≫ g) ≫ (E.baseChange E.structureMap).zero := by
  apply (E.isPullback_baseChange E.structureMap).hom_ext
  · rw [Category.assoc, toBaseChangeSelf_fst, h0]
    simp [reassoc_of% hg.w, pullbackSection_fst]
  · simp [toBaseChangeSelf_structureMap]

include h0 in
/-- **Every point of a base change of `E` is a base change of the universal point**, along the
morphism `S' ⟶ E` it defines. -/
theorem pointsPullback_universalPoint (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    pointsPullback (isPullback_toBaseChangeSelf hg P') (zero_toBaseChangeSelf hg h0 P')
      E.universalPoint = P' := by
  refine ((eq_pointsPullback_iff _ _).mpr ?_).symm
  apply (E.isPullback_baseChange E.structureMap).hom_ext
  · simp [toBaseChangeSelf_fst]
  · simp [toBaseChangeSelf_structureMap, universalPoint]

/-- Along a morphism `t : T ⟶ S'`, the base change `P'` of an `S`-point `P` of `E` agrees with the
zero section of `E'` exactly when `P` agrees with the zero section of `E` along `t ≫ f`. -/
theorem comp_pointsPullback_left_eq_comp_zero_iff (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap)
    {T : Scheme.{u}} (t : T ⟶ S') :
    t ≫ (pointsPullback hg h0 P).left = t ≫ E'.zero ↔ (t ≫ f) ≫ P.left = (t ≫ f) ≫ E.zero :=
  ⟨fun h ↦ by simpa [h0] using congr($h ≫ g),
    fun h ↦ hg.hom_ext (by simpa [h0] using h) (by simp)⟩

include hg h0 in
/-- **The zero section of a base change is the base change of the zero section.** For a pullback
square of elliptic curves over `f : S' ⟶ S`, the square formed by the zero sections, `f` and `g`
is a pullback square. -/
theorem isPullback_zero_of_isPullback : IsPullback E'.zero f g E.zero :=
  hg.of_sections E.zero_comp E'.zero_comp h0

include hg h0 in
/-- **A section of a base change meets the zero section where its image does.** For a pullback
square of elliptic curves over `f : S' ⟶ S`, an `S'`-point `P` of `E'` meets the zero section of
`E'` at a point `s'` of `S'` exactly when `g` sends `P s'` to the value of the zero section of `E`
at `f s'`. -/
theorem left_apply_eq_zero_iff_of_isPullback (P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap)
    (s' : S') : P.left s' = E'.zero s' ↔ g (P.left s') = E.zero (f s') := by
  simpa [hom_one_left] using left_apply_eq_iff_of_isPullback (G := Over.mk E.structureMap)
    (G' := Over.mk E'.structureMap) hg P (y' := 1) (y := 1) (by simp [hom_one_left, h0]) s'

/-- **A base-changed point meets the zero section exactly over the points where the original
point does.** For a pullback square of elliptic curves over `f : S' ⟶ S` and an `S`-point `P` of
`E`, the base change `P'` of `P` agrees with the zero section of `E'` at a point `s'` of `S'` if and
only if `P` agrees with the zero section of `E` at `f s'`. -/
theorem pointsPullback_left_apply_eq_zero_iff (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap)
    (s' : S') :
    (pointsPullback hg h0 P).left s' = E'.zero s' ↔ P.left (f s') = E.zero (f s') := by
  rw [left_apply_eq_zero_iff_of_isPullback hg h0, ← Scheme.Hom.comp_apply,
    pointsPullback_left_comp, Scheme.Hom.comp_apply]

include hg h0 in
/-- For compatible sections in a cartesian square of pointed elliptic curves, a multiple of
the pulled-back section is zero exactly when the original multiple is zero along the base map. -/
theorem pow_eq_one_iff_of_isPullback
    {P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap}
    {Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : P.left ≫ g = f ≫ Q.left) (n : ℕ) :
    P ^ n = 1 ↔ f ≫ (Q ^ n).left = f ≫ E.zero := by
  rw [(eq_pointsPullback_iff hg h0).mpr hP, ← map_pow]
  simpa [Over.OverMorphism.ext_iff, hom_one_left] using
    comp_pointsPullback_left_eq_comp_zero_iff hg h0 (Q ^ n) (𝟙 S')

include hg h0 in
/-- For compatible sections in a cartesian square of pointed elliptic curves, their multiples
meet the zero sections at corresponding points of the bases. -/
theorem pow_left_apply_eq_zero_iff_of_isPullback
    {P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap}
    {Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : P.left ≫ g = f ≫ Q.left) (n : ℕ) (s' : S') :
    (P ^ n).left s' = E'.zero s' ↔ (Q ^ n).left (f s') = E.zero (f s') := by
  rw [(eq_pointsPullback_iff hg h0).mpr hP, ← map_pow]
  exact pointsPullback_left_apply_eq_zero_iff hg h0 (Q ^ n) s'

/-- **The divisor of a base-changed point.** The ideal sheaf of the base change `P'` of an
`S`-point `P` of `E`, which cuts out the divisor `[P']` on `E'`, is the inverse image along `g` of
the ideal sheaf of `P`. -/
theorem ker_pointsPullback_left (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    (pointsPullback hg h0 P).left.ker = P.left.ker.comap g := by
  have := P.left.isClosedImmersion_of_comp_eq_id (f := E.structureMap) (left_comp_structureMap P)
  exact hg.ker_eq_comap_of_comp_eq_id (left_comp_structureMap P) (left_comp_structureMap _)
    (pointsPullback_left_comp hg h0 P)

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
