/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Points of a scheme over `Spec k` as morphisms over `Spec k`

For a scheme `X` with structure morphism `f : X ⟶ Spec k` and a `k`-algebra `R`, the `R`-points of
`X` are the morphisms `Spec R ⟶ X` over `Spec k`
(`TauCeti.SchemePointTopology.Points`). They are the morphisms from `Spec R` to `X` in the category
`Over (Spec k)` (`TauCeti.SchemePointTopology.overHomEquiv`).

This file needs no topology on `R`: the chart topology on these points is built in
`TauCeti.Topology.Algebra.PointTopology.Scheme.Basic`, and the points of affine schemes over an
affine base are computed in `TauCeti.AlgebraicGeometry.RationalPoint.Affine`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The `R`-points of a scheme with structure morphism `f`, including the condition of
being a morphism over `Spec k`. -/
abbrev Points :=
  {x : Spec (.of R) ⟶ X // x ≫ f = Spec.algebraMap k R}

/-- An `R`-point of a scheme `X` over `Spec k` is a morphism over `Spec k`. -/
instance isOver_val [X.Over (Spec (.of k))] (x : Points (R := R) (X ↘ Spec (.of k))) :
    x.val.IsOver (Spec (.of k)) :=
  ⟨x.property⟩

variable (R) in
/-- The `R`-points of a scheme `X` over `Spec k` are the morphisms from `Spec R` to `X` in the
category of schemes over `Spec k`. -/
noncomputable def overHomEquiv (X : Over (Spec (.of k))) :
    (Over.mk (Spec.algebraMap k R) ⟶ X) ≃ Points (R := R) X.hom where
  toFun g := ⟨g.left, Over.w g⟩
  invFun x := Over.homMk x.val x.property
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying morphism of the point of a morphism from `Spec R` over `Spec k`. -/
@[simp]
theorem overHomEquiv_apply_val {X : Over (Spec (.of k))} (g : Over.mk (Spec.algebraMap k R) ⟶ X) :
    (overHomEquiv R X g).val = g.left :=
  (rfl)

/-- The underlying morphism of the morphism over `Spec k` of a point. -/
@[simp]
theorem overHomEquiv_symm_apply_left {X : Over (Spec (.of k))} (x : Points (R := R) X.hom) :
    ((overHomEquiv R X).symm x).left = x.val :=
  (rfl)

end TauCeti.SchemePointTopology
