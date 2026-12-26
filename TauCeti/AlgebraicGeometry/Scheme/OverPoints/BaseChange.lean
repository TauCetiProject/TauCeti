/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Points of a scheme under morphisms and change of the base

Let `X` be a scheme over `Spec k` and `R` a `k`-algebra. A morphism over `Spec k` acts on the
`R`-points by composition (`TauCeti.SchemePointTopology.map`). For a `k`-algebra `K` and a
`K`-algebra `R`, an `R`-point of a scheme over `Spec K` is also an `R`-point over `Spec k`
(`TauCeti.SchemePointTopology.restrictBase`). The two together give the map on `R`-points of a
morphism of schemes over `Spec K ⟶ Spec k`. For the projection of a base change to `Spec K` this map
is a bijection (`TauCeti.SchemePointTopology.pointsBaseChangeEquiv`,
`TauCeti.SchemePointTopology.coe_pointsBaseChangeEquiv`).

This file needs no topology on `R`. The continuity of these maps is in
`TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality` and
`TauCeti.Topology.Algebra.PointTopology.Scheme.BaseChange`.

## Main definitions

* `TauCeti.SchemePointTopology.map`: the map on points of a morphism over the base.
* `TauCeti.SchemePointTopology.restrictBase`: an `R`-point over `Spec K` as an `R`-point over
  `Spec k`.
* `TauCeti.SchemePointTopology.pointsBaseChangeEquiv`: the `R`-points of the base change `P` of `Y`
  to `Spec K` are the `R`-points of `Y`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.SchemePointTopology

section Map

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}

/-- The map on scheme-valued points induced by a morphism over the base. -/
noncomputable def map (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : Points (R := R) fX) :
    Points (R := R) fY :=
  ⟨x.val ≫ g, by rw [Category.assoc, hg, x.property]⟩

/-- The underlying morphism of the image of a point is its composite with `g`. -/
@[simp]
theorem map_val (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : Points (R := R) fX) :
    (map g hg x).val = x.val ≫ g :=
  (rfl)

end Map

section RestrictBase

variable {k K R : Type u} [CommRing k] [CommRing K] [CommRing R] [Algebra k K] [Algebra k R]
  [Algebra K R] [IsScalarTower k K R] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- An `R`-point of a scheme over `Spec K` is an `R`-point over `Spec k`, for the structure
morphism followed by `Spec K ⟶ Spec k`. -/
def restrictBase (x : Points (R := R) f) : Points (R := R) (f ≫ Spec.algebraMap k K) :=
  ⟨x.val, by rw [← Category.assoc, x.property, Spec.algebraMap_comp_algebraMap]⟩

/-- An `R`-point over `Spec K`, seen over `Spec k`, has the same underlying morphism. -/
@[simp]
theorem restrictBase_val (x : Points (R := R) f) :
    (restrictBase (k := k) f x).val = x.val :=
  (rfl)

/-- Seeing points over `Spec K` as points over `Spec k` is injective. -/
theorem restrictBase_injective : Function.Injective (restrictBase (k := k) (R := R) f) :=
  fun x y h ↦ Subtype.ext <| by
    rw [← restrictBase_val (k := k) f x, ← restrictBase_val (k := k) f y, h]

end RestrictBase

section BaseChange

variable {k K R : Type u} [CommRing k] [CommRing K] [CommRing R] [Algebra k K] [Algebra k R]
  [Algebra K R] [IsScalarTower k K R] {Y P : Scheme.{u}} {g : Y ⟶ Spec (.of k)}
  {π : P ⟶ Spec (.of K)} {q : P ⟶ Y} (hP : IsPullback q π g (Spec.algebraMap k K))

/-- **Points of a base change.** If `P` is the base change to `Spec K` of a scheme `Y` over
`Spec k`, with projection `q : P ⟶ Y`, then the `R`-points of `P` over `Spec K` are the `R`-points
of `Y` over `Spec k`, through composition with `q`, for every `K`-algebra `R`. The inverse pairs a
point of `Y` with the structure morphism `Spec R ⟶ Spec K`. -/
noncomputable def pointsBaseChangeEquiv : Points (R := R) π ≃ Points (R := R) g where
  toFun x := ⟨x.val ≫ q, by
    rw [Category.assoc, hP.w, ← Category.assoc, x.property, Spec.algebraMap_comp_algebraMap]⟩
  invFun y := ⟨hP.lift y.val (Spec.algebraMap K R) (by
    rw [y.property, Spec.algebraMap_comp_algebraMap]), hP.lift_snd _ _ _⟩
  left_inv x := Subtype.ext (hP.hom_ext (hP.lift_fst _ _ _) (by rw [hP.lift_snd, x.property]))
  right_inv y := Subtype.ext (hP.lift_fst _ _ _)

/-- The point of `Y` of a point of the base change is its composite with the projection. -/
@[simp]
theorem pointsBaseChangeEquiv_apply_val (x : Points (R := R) π) :
    (pointsBaseChangeEquiv hP x).val = x.val ≫ q :=
  (rfl)

/-- The point of the base change of a point `y` of `Y` is the morphism into the fibre product
given by `y` and the structure morphism `Spec R ⟶ Spec K`. -/
@[simp]
theorem pointsBaseChangeEquiv_symm_apply_val (y : Points (R := R) g) :
    ((pointsBaseChangeEquiv hP).symm y).val = hP.lift y.val (Spec.algebraMap K R) (by
      rw [y.property, Spec.algebraMap_comp_algebraMap]) :=
  (rfl)

/-- The point of the base change of a point `y` of `Y`, composed with the projection `q : P ⟶ Y`,
is `y`. -/
theorem pointsBaseChangeEquiv_symm_apply_val_comp (y : Points (R := R) g) :
    ((pointsBaseChangeEquiv hP).symm y).val ≫ q = y.val :=
  hP.lift_fst _ _ _

/-- The bijection between the points of a base change and the points of `Y` is the map on points of
the projection `q : P ⟶ Y`, for points over `Spec k`. -/
theorem coe_pointsBaseChangeEquiv :
    ⇑(pointsBaseChangeEquiv (R := R) hP) = map q hP.w ∘ restrictBase (k := k) π :=
  funext fun _ ↦ Subtype.ext rfl

end BaseChange

end TauCeti.SchemePointTopology
