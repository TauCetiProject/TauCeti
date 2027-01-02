/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Projection
import all TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Projection

/-!
# Points of the base change of a finite flat commutative group scheme

Let `G` be a finite locally free commutative group scheme over `S` and `f : T ⟶ S`. The points of
the base change of `G` along `f` with values in a scheme over `T` are points of `G`, naturally in
`G` and in the test scheme. This is `TauCeti.GroupScheme.baseChangePointMulEquiv`, stated for
`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.baseChange`.

## Main definitions

* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.baseChangePointMulEquiv`: the points of a
  base change.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {S T : Scheme.{u}} (G : FiniteFlatCommGroupScheme S)

/-- **The points of the base change** of `G` along `f : T ⟶ S` with values in a scheme `Z` over `T`
are the points of `G` with values in `Z`, viewed over `S`, by projection to `G`. -/
noncomputable def baseChangePointMulEquiv (f : T ⟶ S) (Z : Over T) :
    (Z ⟶ (G.baseChange f).toOver) ≃* ((Over.map f).obj Z ⟶ G.toOver) :=
  -- by definition of the base change, `(G.baseChange f).toOver` is the object underlying
  -- `(Over.pullback f).mapGrp.obj (Grp.mk G.toOver)`
  GroupScheme.baseChangePointMulEquiv f (Grp.mk G.toOver) Z

/-- The point of `G` given by a point of the base change is its projection to `G`. -/
@[simp]
theorem baseChangePointMulEquiv_apply_left (f : T ⟶ S) {Z : Over T}
    (y : Z ⟶ (G.baseChange f).toOver) :
    (G.baseChangePointMulEquiv f Z y).left = y.left ≫ G.baseChangeπ f := by
  rw [baseChangeπ_eq_fst]
  -- both sides agree with those for the pullback functor, as in `baseChangePointMulEquiv`
  exact GroupScheme.baseChangePointMulEquiv_apply_left f (Grp.mk G.toOver) Z y

/-- The lift of a point of `G` to the base change projects to the point. -/
@[reassoc (attr := simp)]
theorem baseChangePointMulEquiv_symm_left_comp_baseChangeπ (f : T ⟶ S) {Z : Over T}
    (y : (Over.map f).obj Z ⟶ G.toOver) :
    ((G.baseChangePointMulEquiv f Z).symm y).left ≫ G.baseChangeπ f = y.left := by
  rw [← baseChangePointMulEquiv_apply_left, MulEquiv.apply_symm_apply]

/-- The identification of points of a base change is natural in the group scheme. -/
theorem baseChangePointMulEquiv_naturality_right {G H : FiniteFlatCommGroupScheme S} (a : G ⟶ H)
    (f : T ⟶ S) {Z : Over T} (y : Z ⟶ (G.baseChange f).toOver) :
    H.baseChangePointMulEquiv f Z (y ≫ ((baseChangeFunctor f).map a).hom.hom.hom) =
      G.baseChangePointMulEquiv f Z y ≫ a.hom.hom.hom := by
  rw [map_over]
  -- the base changes are those of the pullback functor, as in `baseChangePointMulEquiv`
  exact GroupScheme.baseChangePointMulEquiv_naturality_right f (G := Grp.mk G.toOver)
    (H := Grp.mk H.toOver) Z a.hom.hom.hom y

variable {G}

/-- The identification of points of a base change is natural in the test scheme. -/
theorem baseChangePointMulEquiv_naturality_left (f : T ⟶ S) {Z Z' : Over T} (t : Z' ⟶ Z)
    (y : Z ⟶ (G.baseChange f).toOver) :
    G.baseChangePointMulEquiv f Z' (t ≫ y) =
      (Over.map f).map t ≫ G.baseChangePointMulEquiv f Z y :=
  -- the base change is that of the pullback functor, as in `baseChangePointMulEquiv`
  GroupScheme.baseChangePointMulEquiv_naturality_left f (Grp.mk G.toOver) t y

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
