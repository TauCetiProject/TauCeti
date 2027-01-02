/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Rational points in the slice over a field

Global points of a scheme over a field are morphisms from the monoidal unit of the slice.
The underlying point `Over.pointValue p` of a rational point `p` is the image of the closed point
of the field spectrum; a morphism preserves equality of the connected components of underlying
points. When the scheme is a monoid object, the underlying point of a product
`p * q` of rational points is the image of the underlying point of `q` under left multiplication
by `p`, and the underlying point of `1` is that of the unit `η`. For a group object, the underlying
point of `p * q` is also the image of the underlying point of `p` under right translation by `q`.

A rational value of a morphism over `K` can be computed after an extension of scalars
(`TauCeti.AlgebraicGeometry.comp_eq_of_comp_left_eq`).

Over an algebraically closed field, closed points of a locally finite-type scheme give rational
points, and the value at the closed point of the field spectrum determines a rational point.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

variable {k : Type u} [Field k]

local notation "pt" => IsLocalRing.closedPoint k

namespace CategoryTheory.Over

/-- The underlying point of a rational point `p : 𝟙_ (Over (Spec k)) ⟶ X`: the image under
`p.left` of the closed point of `Spec k`. -/
noncomputable abbrev pointValue {X : Over (Spec (.of k))} (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    X.left :=
  p.left (IsLocalRing.closedPoint k)

/-- The underlying point of a composite is the image of the underlying point. -/
@[simp]
theorem pointValue_comp {X Y : Over (Spec (.of k))} (p : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (f : X ⟶ Y) : pointValue (p ≫ f) = f.left (pointValue p) :=
  (rfl)

/-- A morphism sends rational points whose underlying points lie in the same connected component
to rational points whose underlying points lie in the same connected component. -/
theorem connectedComponent_pointValue_comp_eq {X Y : Over (Spec (.of k))} (f : X ⟶ Y)
    {p q : 𝟙_ (Over (Spec (.of k))) ⟶ X}
    (h : connectedComponent (pointValue p) = connectedComponent (pointValue q)) :
    connectedComponent (pointValue (p ≫ f)) = connectedComponent (pointValue (q ≫ f)) := by
  rw [pointValue_comp, pointValue_comp]
  exact connectedComponent_eq (f.left.continuous.image_connectedComponent_subset _
    ⟨_, h ▸ mem_connectedComponent, rfl⟩)

/-- The underlying point of a product of rational points of a monoid object is the image of the
underlying point of the second factor under left multiplication by the first. -/
theorem pointValue_mul {X : Over (Spec (.of k))} [MonObj X] (p q : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    pointValue (p * q) = (TauCeti.MonObj.mulLeft p).left (pointValue q) := by
  rw [← pointValue_comp, TauCeti.MonObj.comp_mulLeft, toUnit_unit, Category.id_comp]

/-- The underlying point of a product of rational points of a group object is the image of the
underlying point of the first factor under right translation by the second. -/
theorem pointValue_mul_eq_mulRight {X : Over (Spec (.of k))} [GrpObj X]
    (p q : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    pointValue (p * q) = (GrpObj.mulRight q).hom.left (pointValue p) := by
  rw [← pointValue_comp, TauCeti.comp_mulRight_hom, toUnit_unit, Category.id_comp]

/-- The underlying point of the rational point `1` of a monoid object is that of its unit. -/
@[simp]
theorem pointValue_one {X : Over (Spec (.of k))} [MonObj X] :
    pointValue (1 : 𝟙_ (Over (Spec (.of k))) ⟶ X) = pointValue η[X] := by
  rw [Hom.one_def, toUnit_unit, Category.id_comp]

end CategoryTheory.Over

/-- Left translation by a rational point evaluated at another is right translation by the
second point evaluated at the first. -/
theorem CategoryTheory.Over.Hom.leftTranslation_apply_point {G : Over (Spec (.of k))}
    [GrpObj G] (a b : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (TauCeti.leftTranslation a).hom.left (b.left pt) =
      (GrpObj.mulRight b).hom.left (a.left pt) := by
  rw [← Over.pointValue_comp, TauCeti.comp_leftTranslation_hom_eq_comp_mulRight,
    Over.pointValue_comp]

/-- Evaluate the section that fixes the left factor at a rational point. -/
theorem CategoryTheory.Over.Hom.point_lift_const_left_apply {A B : Over (Spec (.of k))}
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) (b : 𝟙_ (Over (Spec (.of k))) ⟶ B) :
    (lift (toUnit B ≫ a) (𝟙 B)).left (b.left pt) = (lift a b).left pt := by
  rw [← Over.pointValue_comp, comp_lift]
  simp [Over.pointValue]

/-- Evaluate the section that fixes the right factor at a rational point. -/
theorem CategoryTheory.Over.Hom.point_lift_const_right_apply {A B : Over (Spec (.of k))}
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) (b : 𝟙_ (Over (Spec (.of k))) ⟶ B) :
    (lift (𝟙 A) (toUnit A ≫ b)).left (a.left pt) = (lift a b).left pt := by
  rw [← Over.pointValue_comp, comp_lift]
  simp [Over.pointValue]

namespace TauCeti.AlgebraicGeometry

variable {K L : Type u} [Field K] [CommRing L] [Nontrivial L] [Algebra K L]

/-- Let `L` be a nonzero algebra over a field `K`, and let `f` be the composite of a morphism
`π : P ⟶ X`, for instance the projection of `P = X_L`, with a morphism `g : X ⟶ G` over `K`. If the
value of `f` at an `L`-point `x₁` of `P` over a rational point `x₀` of `X` is a rational point `y₀`
of `G`, then `y₀` is the value of `g` at `x₀`. -/
theorem comp_eq_of_comp_left_eq {X G : Over (Spec (.of K))} {P : Scheme.{u}} {π : P ⟶ X.left}
    {f : P ⟶ G.left} {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X} {y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ G}
    {x₁ : Spec (.of L) ⟶ P} (hx₁π : x₁ ≫ π = Spec.algebraMap K L ≫ x₀.left)
    (hx₁f : x₁ ≫ f = Spec.algebraMap K L ≫ y₀.left) {g : X ⟶ G} (hg : π ≫ g.left = f) :
    x₀ ≫ g = y₀ := by
  ext1
  refine (cancel_epi (Spec.algebraMap K L)).mp ?_
  rw [← hx₁f, ← hg, reassoc_of% hx₁π, Over.comp_left]

end TauCeti.AlgebraicGeometry

namespace TauCeti.RationalPoint

variable [IsAlgClosed k]

/-- The rational point over an algebraically closed field at a closed point. -/
noncomputable def pointOfClosedPoint {A : Over (Spec (.of k))} [LocallyOfFiniteType A.hom]
    (x : A.left) (hx : IsClosed {x}) : 𝟙_ (Over (Spec (.of k))) ⟶ A :=
  Over.homMk (AlgebraicGeometry.pointOfClosedPoint A.hom x hx) (pointOfClosedPoint_comp A.hom x hx)

/-- The underlying scheme morphism of a rational point constructed from a closed point. -/
@[simp]
theorem pointOfClosedPoint_left {A : Over (Spec (.of k))} [LocallyOfFiniteType A.hom]
    (x : A.left) (hx : IsClosed {x}) :
    (pointOfClosedPoint x hx).left = AlgebraicGeometry.pointOfClosedPoint A.hom x hx :=
  (rfl)

/-- The rational point associated to a closed point evaluates to that point. -/
theorem pointOfClosedPoint_apply {A : Over (Spec (.of k))} [LocallyOfFiniteType A.hom]
    (x : A.left) (hx : IsClosed {x}) (z : (𝟙_ (Over (Spec (.of k)))).left) :
    (pointOfClosedPoint x hx).left z = x :=
  AlgebraicGeometry.pointOfClosedPoint_apply A.hom x hx z

/-- Rational points of a locally finite-type scheme are determined by their image points. -/
theorem point_ext {A : Over (Spec (.of k))} [LocallyOfFiniteType A.hom]
    {x y : 𝟙_ (Over (Spec (.of k))) ⟶ A} (h : x.left pt = y.left pt) : x = y :=
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq A.hom x.w y.w h)

end TauCeti.RationalPoint
