/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
-- Proof-only: base change preserves the degree of an isogeny.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree

/-!
# Faithful additive base change of morphisms of elliptic curves

For an elliptic target, base change of isogenies extends to an additive map on `Isogeny.Hom`
(an `AddMonoidHom`): the tautological point of a transported morphism is the transported
tautological point, and field embeddings preserve the point-group law. It preserves identity
and composition and is injective along every homomorphism of fields. Thus identities between
sums and composites can be checked after extending the ground field, for example to a separable
closure. Base change also commutes with the action on points,
the place of a transported point restricting to the place of the point; so statements about the
action on points, too, can be checked after extending the ground field.

The construction reuses `Isogeny.map`, Mathlib's additive map on points `Affine.Point.map`,
and the identification of morphisms with their tautological points in `Isogeny.Hom.Add`.

## Main definitions and results

* `TauCeti.Isogeny.Hom.map`: additive transport along a homomorphism of fields.
* `TauCeti.Isogeny.Hom.map_injective`: transport reflects equality.
* `TauCeti.Isogeny.Hom.tautologicalPoint_map`: compatibility with tautological points.
* `TauCeti.Isogeny.Hom.comp_map`: preservation of composition.
* `TauCeti.Isogeny.Hom.degree_map`: preservation of the degree.
* `TauCeti.Isogeny.Hom.pointMap_map`: compatibility with the action on points.
* `TauCeti.Isogeny.Hom.pointMap_map_algebraMap_map`: compatibility of the action on points of the
  base changes `W⁄L` and `W⁄M` with Mathlib's point map along an algebra homomorphism `L →ₐ[F] M`;
  for an automorphism of `L` over `F` this is Galois equivariance.
* `TauCeti.Isogeny.Hom.pointMap_map_algebraMap_genericPoint` and
  `TauCeti.Isogeny.Hom.pointMap_map_algebraMap_map_genericPoint`: the base change of `f` to `F(W₁)`
  sends `W₁.genericPoint` to `f.tautologicalPoint`, and along `σ : F(W₁) →ₐ[F] M` sends
  `Point.map σ W₁.genericPoint` to `Point.map σ f.tautologicalPoint`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2 and III.4.
-/

public section

open Polynomial WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F K L : Type*} [Field F] [Field K] [Field L]
  {W₁ W₂ W₃ : WeierstrassCurve.Affine F}

open scoped Classical in
/-- The underlying function of `Hom.map`: transport a morphism along a homomorphism of its
ground field, with zero sent to zero. -/
private noncomputable def mapFun (f : F →+* K) (h : Hom W₁ W₂) : Hom (W₁.map f) (W₂.map f) :=
  if hh : h = 0 then 0 else ofIsogeny ((toIsogeny hh).map f)

private theorem mapFun_zero (f : F →+* K) : mapFun f (0 : Hom W₁ W₂) = 0 := by
  classical
  simp [mapFun]

private theorem mapFun_ofIsogeny (φ : Isogeny W₁ W₂) (f : F →+* K) :
    mapFun f (ofIsogeny φ) = ofIsogeny (φ.map f) := by
  classical
  simp [mapFun]

variable [W₂.IsElliptic]

open scoped Classical in
private theorem tautologicalPoint_mapFun (h : Hom W₁ W₂) (f : F →+* K) :
    (mapFun f h).tautologicalPoint =
      AddEquiv.cast (M := fun V : WeierstrassCurve (W₁.map f).FunctionField ↦ V.toAffine.Point)
        (i := (W₂⁄W₁.FunctionField).map (FunctionField.map W₁ f))
        (j := (W₂.map f)⁄(W₁.map f).FunctionField)
        (FunctionField.map_map_algebraMap W₁ f W₂)
        (Point.mapAlong (W := W₂⁄W₁.FunctionField)
          (FunctionField.map W₁ f) (FunctionField.map W₁ f).injective
          h.tautologicalPoint) := by
  classical
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
  · rw [mapFun_zero, tautologicalPoint_zero, tautologicalPoint_zero, Point.mapAlong_zero,
      map_zero]
  -- `erw` unfolds the base-change spelling in the endpoints of the explicit curve cast.
  erw [mapFun_ofIsogeny, tautologicalPoint_ofIsogeny, tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero φ.pullback),
    Point.mapAlong_some, AddEquiv.cast_apply,
    Point.cast_some (FunctionField.map_map_algebraMap W₁ f W₂),
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero (φ.map f).pullback)]
  simp only [CoordinatePullback.xCoord_tautologicalPoint,
    CoordinatePullback.yCoord_tautologicalPoint, Isogeny.map_pullback,
    CoordinatePullback.map_of_X, CoordinatePullback.map_root]
  rfl

/-- **Base change of morphisms** along a homomorphism of ground fields, as an additive map: it
sends zero to zero and preserves the group-law sum of morphisms. -/
noncomputable def map (f : F →+* K) : Hom W₁ W₂ →+ Hom (W₁.map f) (W₂.map f) where
  toFun := mapFun f
  map_zero' := mapFun_zero f
  map_add' h h' := by
    classical
    let := (FunctionField.map W₁ f).toAlgebra
    apply tautologicalPoint_injective
    simp only [tautologicalPoint_mapFun, tautologicalPoint_add]
    -- `erw` also identifies the ring homomorphism with the algebra map of `toAlgebra`.
    erw [Point.mapAlong_eq_map (F := W₁.FunctionField) (K := (W₁.map f).FunctionField),
      Point.mapAlong_eq_map (F := W₁.FunctionField) (K := (W₁.map f).FunctionField),
      Point.mapAlong_eq_map (F := W₁.FunctionField) (K := (W₁.map f).FunctionField),
      map_add, map_add]

/-- Base change on nonzero morphisms is the existing base change of isogenies. -/
@[simp]
theorem ofIsogeny_map (φ : Isogeny W₁ W₂) (f : F →+* K) :
    map f (ofIsogeny φ) = ofIsogeny (φ.map f) :=
  mapFun_ofIsogeny φ f

open scoped Classical in
/-- The tautological point of a transported morphism is its transported tautological point.
The cast identifies the two coefficient maps using the function-field commuting square. -/
@[simp]
theorem tautologicalPoint_map (h : Hom W₁ W₂) (f : F →+* K) :
    (map f h).tautologicalPoint =
      AddEquiv.cast (M := fun V : WeierstrassCurve (W₁.map f).FunctionField ↦ V.toAffine.Point)
        (i := (W₂⁄W₁.FunctionField).map (FunctionField.map W₁ f))
        (j := (W₂.map f)⁄(W₁.map f).FunctionField)
        (FunctionField.map_map_algebraMap W₁ f W₂)
        (Point.mapAlong (W := W₂⁄W₁.FunctionField)
          (FunctionField.map W₁ f) (FunctionField.map W₁ f).injective
          h.tautologicalPoint) :=
  tautologicalPoint_mapFun h f

/-- The coordinate-ring square for the underlying multiplicative maps commutes,
including at the zero morphism. -/
@[simp]
theorem map_coordinateRingMap (h : Hom W₁ W₂) (f : F →+* K) (z : W₂.CoordinateRing) :
    (map f h).toNonUnitalAlgHom (CoordinateRing.map W₂ f z) =
      FunctionField.map W₁ f (h.toNonUnitalAlgHom z) := by
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩ <;> simp

/-- Extending the ground field reflects equality of morphisms. -/
theorem map_injective (f : F →+* K) : Function.Injective (map f : Hom W₁ W₂ → _) := by
  intro h h' hh
  apply Hom.ext
  apply NonUnitalAlgHom.ext
  intro z
  apply (FunctionField.map W₁ f).injective
  simpa using congrArg
    (fun g : Hom (W₁.map f) (W₂.map f) ↦
      g.toNonUnitalAlgHom (CoordinateRing.map W₂ f z)) hh

@[simp]
theorem map_inj (f : F →+* K) {h h' : Hom W₁ W₂} : map f h = map f h' ↔ h = h' :=
  (map_injective f).eq_iff

@[simp]
theorem map_eq_zero_iff (h : Hom W₁ W₂) (f : F →+* K) : map f h = 0 ↔ h = 0 :=
  _root_.map_eq_zero_iff _ (map_injective f)

/-- Base change preserves composition, including composites with zero. -/
@[simp]
theorem comp_map [W₃.IsElliptic] (g : Hom W₂ W₃) (h : Hom W₁ W₂) (f : F →+* K) :
    map f (g.comp h) = (map f g).comp (map f h) := by
  rcases eq_zero_or_exists_ofIsogeny g with rfl | ⟨ψ, rfl⟩
  · simp
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩ <;> simp

/-- **Base change preserves the degree**, the zero morphism included. -/
@[simp]
theorem degree_map (h : Hom W₁ W₂) (f : F →+* K) : (map f h).degree = h.degree := by
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩ <;> simp

/-- Base change preserves identity morphisms. -/
@[simp]
theorem id_map (W : WeierstrassCurve.Affine F) [W.IsElliptic] (f : F →+* K) :
    map f (id W) = id (W.map f) := by
  simp [id_def]

/-- Transport along the identity homomorphism fixes every morphism. Not `@[simp]`: `simp` would
first rewrite `W₁.map (RingHom.id F)` to `W₁` inside the type of the coercion of `map`. -/
theorem map_id (h : Hom W₁ W₂) : map (RingHom.id F) h = h := by
  -- The curve types agree definitionally, as in `WeierstrassCurve.map_id`.
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
  · exact map_zero _
  · rw [ofIsogeny_map]
    exact congrArg ofIsogeny (Isogeny.map_id φ)

/-- Transport is functorial in the ground-field homomorphism. -/
@[simp]
theorem map_map (h : Hom W₁ W₂) (f : F →+* K) (g : K →+* L) :
    map g (map f h) = map (g.comp f) h := by
  -- The curve types agree definitionally, as in `WeierstrassCurve.map_map`.
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
  · rw [map_zero]
    exact (map_zero (map g)).trans (map_zero (map (g.comp f))).symm
  · simp only [ofIsogeny_map]
    exact congrArg ofIsogeny (Isogeny.map_map φ f g)

section PointMap

variable [DecidableEq F] [DecidableEq K] [W₁.IsElliptic]

/-- **Base change commutes with the action on points**: the transported morphism sends the
transported point `P` to the transport of the image of `P`. -/
@[simp]
theorem pointMap_map (h : Hom W₁ W₂) (f : F →+* K) (P : W₁.Point) :
    (map f h).pointMap (P.mapAlong f f.injective) = (h.pointMap P).mapAlong f f.injective := by
  rcases P with _ | ⟨a, b, hP⟩
  · rw [← Point.zero_def, Point.mapAlong_zero, pointMap_zero, pointMap_zero, Point.mapAlong_zero]
  rcases eq_zero_or_exists_ofIsogeny h with rfl | ⟨φ, rfl⟩
  · rw [map_zero, zero_pointMap, zero_pointMap, Point.mapAlong_zero]
  -- the place of the transported point restricts to the place of `P`, so the congruence between
  -- the tautological point and the image of `P` there persists after transport
  have he := W₁.isEquiv_comap_pointPlace_map f hP.1
  have hQ := (pointMap_eq_iff (f := ofIsogeny φ) (P := .some a b hP)).mp rfl
  generalize (ofIsogeny φ).pointMap (.some a b hP) = Q at hQ ⊢
  rw [ofIsogeny_map, pointMap_eq_iff, Point.mapAlong_some, tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    coe_pointEquivDegreeOnePlace_some]
  rw [tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    coe_pointEquivDegreeOnePlace_some] at hQ
  rcases Q with _ | ⟨c, d, hc⟩
  · rw [← Point.zero_def, Point.mapAlong_zero, map_zero, map_zero, sub_zero, mem_polePoints_iff,
      Point.xCoord_some]
    rw [← Point.zero_def, map_zero, map_zero, sub_zero, mem_polePoints_iff,
      Point.xCoord_some] at hQ
    simp only [CoordinatePullback.xCoord_tautologicalPoint, Isogeny.map_pullback,
      CoordinatePullback.map_of_X] at hQ ⊢
    exact Or.inr (he.one_lt_iff_one_lt.mpr (hQ.resolve_left (Point.some_ne_zero _)))
  · rw [Point.mapAlong_some, Point.equivBaseChangeSelf_some,
      some_sub_baseChange_mem_polePoints_iff]
    rw [Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff] at hQ
    simp only [CoordinatePullback.xCoord_tautologicalPoint,
      CoordinatePullback.yCoord_tautologicalPoint, Isogeny.map_pullback,
      CoordinatePullback.map_of_X, CoordinatePullback.map_root] at hQ ⊢
    have h₁ := he.lt_one_iff_lt_one.mpr hQ.1
    have h₂ := he.lt_one_iff_lt_one.mpr hQ.2
    rw [Valuation.comap_apply, _root_.map_sub, FunctionField.map_algebraMap] at h₁ h₂
    exact ⟨h₁, h₂⟩

/-- A morphism transported along equalities of its source and target curves acts on the transported
points by transport. -/
theorem pointMap_cast {V₁ V₁' V₂ V₂' : WeierstrassCurve K} [V₁.IsElliptic]
    [V₂.IsElliptic] [V₁'.IsElliptic] [V₂'.IsElliptic] (e₁ : V₁ = V₁') (e₂ : V₂ = V₂')
    {h : Hom V₁.toAffine V₂.toAffine} {h' : Hom V₁'.toAffine V₂'.toAffine} (hh : HEq h h')
    (P : V₁.toAffine.Point) :
    h'.pointMap (cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₁) P) =
      cast (congrArg (fun V : WeierstrassCurve K ↦ V.toAffine.Point) e₂) (h.pointMap P) := by
  subst e₁ e₂
  cases eq_of_heq hh
  rfl

omit [DecidableEq F] in
/-- **Base change commutes with the point maps along algebra homomorphisms**: for an
`F`-algebra homomorphism `σ : L →ₐ[F] M` of fields, the base change of `h` to `M` sends the image
under `σ` of a point `P` of `W₁⁄L` to the image under `σ` of the image of `P` under the base change
of `h` to `L`. For an automorphism `σ` of `L` over `F` this says that the action of `h` on the
points over `L` is equivariant for the Galois action. -/
theorem pointMap_map_algebraMap_map {L M : Type*} [Field L] [Field M] [Algebra F L] [Algebra F M]
    [DecidableEq L] [DecidableEq M] (h : Hom W₁ W₂) (σ : L →ₐ[F] M)
    (P : (W₁⁄L).toAffine.Point) :
    (map (algebraMap F M) h).pointMap (Point.map σ P) =
      Point.map σ ((map (algebraMap F L) h).pointMap P) := by
  classical
  -- transport `Point.map σ` to the transport `mapAlong σ`, along `(W⁄L).map σ = W⁄M` on both sides
  refine (congrArg _ (Point.map_eq_cast_mapAlong σ P)).trans ?_
  refine (pointMap_cast (W₁.map_baseChange σ) (W₂.map_baseChange σ)
    (h := map (W₁ := W₁.map (algebraMap F L)) (W₂ := W₂.map (algebraMap F L)) (σ : L →+* M)
      (map (algebraMap F L) h)) ?_ _).trans ?_
  · rw [map_map]
    exact congr_arg_heq (fun g ↦ map g h) σ.comp_algebraMap
  · exact (congrArg _ (pointMap_map _ _ P)).trans (Point.map_eq_cast_mapAlong σ _).symm

end PointMap

section GenericPoint

variable [W₁.IsElliptic]

/-- **The base change of a morphism to `F(W₁)` sends the generic point of `W₁` to the tautological
point of the morphism.** -/
theorem pointMap_map_algebraMap_genericPoint [DecidableEq W₁.FunctionField] (f : Hom W₁ W₂) :
    (map (algebraMap F W₁.FunctionField) f).pointMap W₁.genericPoint = f.tautologicalPoint := by
  -- `erw` unfolds the `WeierstrassCurve.baseChange` spelling `(W⁄F(W₁)).toAffine` vs `W.map ι`.
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · erw [map_zero, zero_pointMap, tautologicalPoint_zero]
    rfl
  set ι := algebraMap F W₁.FunctionField
  erw [ofIsogeny_map, pointMap_eq_iff, tautologicalPoint_ofIsogeny, tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero ((φ.map ι).pullback)),
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero φ.pullback),
    genericPoint_eq_some, coe_pointEquivDegreeOnePlace_some, Point.equivBaseChangeSelf_some,
    some_sub_baseChange_mem_polePoints_iff]
  simp only [CoordinatePullback.xCoord_tautologicalPoint,
    CoordinatePullback.yCoord_tautologicalPoint, Isogeny.map_pullback,
    CoordinatePullback.map_of_X, CoordinatePullback.map_root]
  exact ⟨W₁.valuation_pointPlace_genericX_genericY_map_sub_algebraMap_lt_one _,
    W₁.valuation_pointPlace_genericX_genericY_map_sub_algebraMap_lt_one _⟩

/-- **Evaluating a base-changed morphism at an `F`-algebra image of the generic point pushes the
tautological point forward along that `F`-algebra map.** -/
theorem pointMap_map_algebraMap_map_genericPoint {M : Type*} [Field M] [Algebra F M]
    [DecidableEq M] (f : Hom W₁ W₂) (σ : W₁.FunctionField →ₐ[F] M) :
    (map (algebraMap F M) f).pointMap (Point.map σ W₁.genericPoint) =
      Point.map σ f.tautologicalPoint := by
  classical
  rw [pointMap_map_algebraMap_map, pointMap_map_algebraMap_genericPoint]

end GenericPoint

end TauCeti.Isogeny.Hom

end
