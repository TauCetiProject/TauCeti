/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# Homomorphisms and endomorphisms of elliptic curves over a scheme

Let `E` and `E'` be elliptic curves over a scheme `S`, with their group laws. This file regards
`E` as a commutative group scheme over `S`, that is, a commutative group object
`E.toCommGrp` of `Over S`. A homomorphism `E ⟶ E'` of elliptic curves over `S` is then a morphism
`E.toCommGrp ⟶ E'.toCommGrp` of `CommGrp (Over S)`: a morphism of schemes over `S` together with
the property of being a homomorphism of group schemes. A bare morphism of schemes over `S`
carrying zero to zero is not a homomorphism by definition: that every such morphism is one is a
theorem (Katz–Mazur 2.5.1) which this type does not presuppose.

Since `CommGrp (Over S)` is preadditive (`CategoryTheory.CommGrp.instPreadditive`), the
homomorphisms `E.toCommGrp ⟶ E'.toCommGrp` form an abelian group `Hom_S(E, E')`, and the
endomorphisms `End E.toCommGrp` form a ring `End_S(E)` whose multiplication is composition,
`f * g = g ≫ f`. On underlying schemes, the sum of two homomorphisms is their sum under the
addition morphism of `E'`, the zero homomorphism is the composite of the structure morphism of `E`
and the zero section of `E'`, and the negative is the composite with the negation morphism.

In `End_S(E)`, the integer `n` is multiplication by `n` (`EllipticCurveGeom.mulBy`), so the
ring homomorphism `ℤ → End_S(E)` is multiplication by integers. Its image in the category of group
schemes over `S` is the homomorphism whose kernel is the `n`-torsion `E[n]`.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.toCommGrp`: an elliptic curve over `S` as a
  commutative group object of `Over S`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.hom_ext_left`: a homomorphism of elliptic curves is
  determined by its morphism of schemes.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.hom_hom_hom_left_comp_structureMap`: the morphism of
  schemes underlying a homomorphism of elliptic curves commutes with the structure morphisms.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isIso_iff_isIso_hom_hom_hom_left`: a homomorphism of
  elliptic curves is an isomorphism exactly when its morphism of schemes is one.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.locallyOfFinitePresentation_hom_hom_hom_left`: the
  morphism of schemes underlying a homomorphism of elliptic curves is locally of finite
  presentation.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.add_hom_hom_hom_left`,
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero_hom_hom_hom_left` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.neg_hom_hom_hom_left`: the sum, zero and negative
  of homomorphisms on underlying schemes.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.zero_comp_hom_hom_hom_left`,
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.addition_comp_hom_hom_hom_left`,
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.neg_comp_hom_hom_hom_left`, and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_left_comp_hom_hom_hom_left`: homomorphisms
  preserve the zero section, addition, negation, and multiplication by integers on underlying
  schemes.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.homMk_mulBy`: multiplication by `n` is the integer
  `n` of the endomorphism ring.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.3–2.5.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) {E' : EllipticCurveGeom S}

/-- **An elliptic curve as a commutative group scheme.** The elliptic curve `E` over `S`, as the
object `Over.mk E.structureMap` of `Over S` with its commutative group law, is a commutative group
object of `Over S`. The morphisms `E.toCommGrp ⟶ E'.toCommGrp` are the homomorphisms of elliptic
curves over `S`, and they form an abelian group. -/
noncomputable abbrev toCommGrp : CommGrp (Over S) :=
  { X := Over.mk E.structureMap }

/-- **Homomorphisms of elliptic curves are determined by their morphisms of schemes.** -/
theorem hom_ext_left {f g : E.toCommGrp ⟶ E'.toCommGrp}
    (h : f.hom.hom.hom.left = g.hom.hom.hom.left) : f = g :=
  CommGrp.hom_ext _ _ (Over.OverMorphism.ext h)

variable {E} in
/-- The morphism of schemes underlying a homomorphism of elliptic curves over `S` commutes with the
structure morphisms to `S`. -/
@[reassoc]
theorem hom_hom_hom_left_comp_structureMap (f : E.toCommGrp ⟶ E'.toCommGrp) :
    f.hom.hom.hom.left ≫ E'.structureMap = E.structureMap :=
  Over.w f.hom.hom.hom

variable {E} in
/-- **A homomorphism of elliptic curves is an isomorphism exactly when its morphism of schemes is
one.** -/
theorem isIso_iff_isIso_hom_hom_hom_left {f : E.toCommGrp ⟶ E'.toCommGrp} :
    IsIso f ↔ IsIso f.hom.hom.hom.left := by
  let F := CommGrp.forget₂Grp (Over S) ⋙ Grp.forget₂Mon (Over S) ⋙ Mon.forget (Over S) ⋙
    Over.forget S
  -- the forgetful functors only project out the underlying morphism of schemes
  have hF : F.map f = f.hom.hom.hom.left := rfl
  rw [← hF]
  exact ⟨fun _ ↦ F.map_isIso f, fun h ↦ have : IsIso (F.map f) := h; isIso_of_reflects_iso f F⟩

variable {E} in
/-- The morphism of schemes underlying an isomorphism of elliptic curves is an isomorphism. -/
instance isIso_hom_hom_hom_left (f : E.toCommGrp ⟶ E'.toCommGrp) [IsIso f] :
    IsIso f.hom.hom.hom.left :=
  isIso_iff_isIso_hom_hom_hom_left.mp inferInstance

variable {E} in
/-- **Homomorphisms of elliptic curves are locally of finite presentation**: the underlying
morphism of schemes is a morphism over `S` between schemes smooth over `S`. -/
instance locallyOfFinitePresentation_hom_hom_hom_left (f : E.toCommGrp ⟶ E'.toCommGrp) :
    LocallyOfFinitePresentation f.hom.hom.hom.left :=
  have : Smooth E.structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth E'.structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFinitePresentation (f.hom.hom.hom.left ≫ E'.structureMap) := by
    rw [hom_hom_hom_left_comp_structureMap]
    infer_instance
  locallyOfFinitePresentation_of_comp _ E'.structureMap

/-- The sum of two homomorphisms of elliptic curves over `S` is, on underlying schemes, their sum
under the addition morphism of the target. -/
theorem add_hom_hom_hom_left (f g : E.toCommGrp ⟶ E'.toCommGrp) :
    (f + g).hom.hom.hom.left = pullback.lift f.hom.hom.hom.left g.hom.hom.hom.left
      ((Over.w f.hom.hom.hom).trans (Over.w g.hom.hom.hom).symm) ≫ E'.addition := by
  rw [CommGrp.add_hom_hom_hom, hom_mul_left]

/-- The zero homomorphism of elliptic curves over `S` is, on underlying schemes, the structure
morphism of the source followed by the zero section of the target. -/
theorem zero_hom_hom_hom_left :
    (0 : E.toCommGrp ⟶ E'.toCommGrp).hom.hom.hom.left = E.structureMap ≫ E'.zero := by
  simp

/-- The negative of a homomorphism of elliptic curves over `S` is, on underlying schemes, the
homomorphism followed by the negation morphism of the target. -/
theorem neg_hom_hom_hom_left (f : E.toCommGrp ⟶ E'.toCommGrp) :
    (-f).hom.hom.hom.left = f.hom.hom.hom.left ≫ E'.neg := by
  rw [CommGrp.neg_hom_hom_hom, hom_inv_left]

section Underlying

variable {E}

/-- A homomorphism of elliptic curves over `S` carries the zero section of the source to that of
the target. -/
@[reassoc (attr := simp)]
theorem zero_comp_hom_hom_hom_left (F : E.toCommGrp ⟶ E'.toCommGrp) :
    E.zero ≫ F.hom.hom.hom.left = E'.zero := by
  simpa only [one_left] using Over.one_hom_left F.hom.hom.hom

/-- A homomorphism of elliptic curves over `S` intertwines the addition morphisms on underlying
schemes. -/
@[reassoc]
theorem addition_comp_hom_hom_hom_left (F : E.toCommGrp ⟶ E'.toCommGrp) :
    E.addition ≫ F.hom.hom.hom.left =
      pullback.map E.structureMap E.structureMap E'.structureMap E'.structureMap
        F.hom.hom.hom.left F.hom.hom.hom.left (𝟙 S)
        (by simp [hom_hom_hom_left_comp_structureMap])
        (by simp [hom_hom_hom_left_comp_structureMap]) ≫ E'.addition := by
  have h := Over.mul_hom_left F.hom.hom.hom
  simp only [mul_left] at h
  rw [h]
  rfl

/-- A homomorphism of elliptic curves over `S` intertwines the negation morphisms on underlying
schemes. -/
@[reassoc]
theorem neg_comp_hom_hom_hom_left (F : E.toCommGrp ⟶ E'.toCommGrp) :
    E.neg ≫ F.hom.hom.hom.left = F.hom.hom.hom.left ≫ E'.neg := by
  have h := congrArg Over.Hom.left (GrpObj.inv_hom F.hom.hom.hom)
  simpa only [Over.comp_left, inv_left] using h

/-- A homomorphism of elliptic curves over `S` commutes with multiplication by any integer `n` on
underlying schemes. -/
@[reassoc]
theorem mulBy_left_comp_hom_hom_hom_left (F : E.toCommGrp ⟶ E'.toCommGrp) (n : ℤ) :
    (E.mulBy n).left ≫ F.hom.hom.hom.left = F.hom.hom.hom.left ≫ (E'.mulBy n).left := by
  have h : E.mulBy n ≫ F.hom.hom.hom = F.hom.hom.hom ≫ E'.mulBy n := by
    rw [mulBy_eq_zpow, GrpObj.zpow_comp, Category.id_comp, comp_mulBy]
  exact congrArg Over.Hom.left h

end Underlying

/-! ### Multiplication by an integer in the endomorphism ring -/

/-- **Multiplication by `n` is the integer `n` of the endomorphism ring.** The homomorphism of
elliptic curves given by `[n] : E ⟶ E` is the image of `n` under `ℤ → End_S(E)`. -/
theorem homMk_mulBy (n : ℤ) :
    CommGrp.homMk (A := E.toCommGrp) (B := E.toCommGrp) (E.mulBy n) =
      (n : End E.toCommGrp).asHom :=
  CommGrp.hom_ext _ _ <| by
    rw [CommGrp.homMk_hom_hom_hom, CommGrp.intCast_hom_hom_hom, mulBy_eq_zpow]

/-- The integer `n` of the endomorphism ring of `E` is multiplication by `n`. This takes priority
over the general `CategoryTheory.CommGrp.intCast_hom_hom_hom`, so that `E.mulBy n` is the simp
normal form. -/
@[simp high]
theorem intCast_hom_hom_hom (n : ℤ) :
    (n : End E.toCommGrp).asHom.hom.hom.hom = E.mulBy n := by
  rw [← homMk_mulBy, CommGrp.homMk_hom_hom_hom]

/-- The natural number `n` of the endomorphism ring of `E` is multiplication by `n`. -/
theorem natCast_hom_hom_hom (n : ℕ) :
    (n : End E.toCommGrp).asHom.hom.hom.hom = E.mulBy n := by
  rw [← Int.cast_natCast, intCast_hom_hom_hom]

/-- The image of the integer `n` of the endomorphism ring of `E` in the category of group schemes
over `S` is multiplication by `n`. -/
@[simp]
theorem forget₂Grp_map_intCast (n : ℤ) :
    (CommGrp.forget₂Grp (Over S)).map (n : End E.toCommGrp).asHom = Grp.ofHom (E.mulBy n) :=
  Grp.hom_ext _ _ <| by
    rw [CommGrp.forget₂Grp_map_hom, Grp.ofHom_hom_hom, intCast_hom_hom_hom]

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
