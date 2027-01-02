/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.BaseChange.Tower
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# Points of a Weierstrass curve along an extension of the base ring

Let `W` be a Weierstrass curve over a commutative ring `F`, let `L` be a commutative `F`-algebra,
and let `f : K → Ω` be an `F`-algebra homomorphism from a field `K` over `F` to a field `Ω` over
`L`; for instance `L` is a completion of a number field `F` and `f` is an embedding of algebraic
closures. Applying `f` to coordinates maps the points of `W` over `K` to the points of `W⁄L` over
`Ω`. This is Mathlib's `WeierstrassCurve.Affine.Point.map`, followed by the identification of `W⁄Ω`
with `(W⁄L)⁄Ω`.

## Main definitions

* `WeierstrassCurve.pointBaseChange`: the homomorphism `W(K) → (W⁄L)(Ω)` given by `f`.

## Main results

* `WeierstrassCurve.pointBaseChange_eq_cast_mapAlong`: it is
  `WeierstrassCurve.Affine.Point.mapAlong` along `f`, read on `W⁄L`.
* `WeierstrassCurve.pointBaseChange_injective`, `WeierstrassCurve.pointBaseChange_surjective`: it
  is injective, and surjective if `f` is.
* `WeierstrassCurve.pointBaseChange_map`: it is equivariant, in particular for Galois actions.
-/

public section

noncomputable section

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} (L : Type*) {Ω : Type*} [CommRing F] [Field K] [CommRing L] [Field Ω]
  [DecidableEq K] [DecidableEq Ω] [Algebra F K] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
  [IsScalarTower F L Ω] (W : WeierstrassCurve F) (f : K →ₐ[F] Ω)

/-- The homomorphism `W(K) → (W⁄L)(Ω)` applying an `F`-algebra homomorphism `f : K → Ω` to the
coordinates of a point: Mathlib's `WeierstrassCurve.Affine.Point.map`, followed by the
identification of `W⁄Ω` with `(W⁄L)⁄Ω`. -/
def pointBaseChange : (W⁄K).toAffine.Point →+ ((W⁄L)⁄Ω).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve Ω ↦ V.toAffine.Point)
    (W.baseChange_baseChange (A := L) Ω).symm).toAddMonoidHom.comp
      (Affine.Point.map (W' := W) f)

/-- `pointBaseChange` is Mathlib's point map along `f`, read on `W⁄L` through the identification of
`W⁄Ω` with `(W⁄L)⁄Ω`. -/
theorem pointBaseChange_apply (P : (W⁄K).toAffine.Point) :
    W.pointBaseChange L f P =
      AddEquiv.cast (M := fun V : WeierstrassCurve Ω ↦ V.toAffine.Point)
        (W.baseChange_baseChange (A := L) Ω).symm (Affine.Point.map f P) :=
  (rfl)

/-- `pointBaseChange` is `WeierstrassCurve.Affine.Point.mapAlong` along `f`, read on `W⁄L` through
the identification of `(W⁄K).map f` with `(W⁄L)⁄Ω`. -/
theorem pointBaseChange_eq_cast_mapAlong (P : (W⁄K).toAffine.Point) :
    W.pointBaseChange L f P =
      AddEquiv.cast (M := fun V : WeierstrassCurve Ω ↦ V.toAffine.Point)
        ((W.map_baseChange f).trans (W.baseChange_baseChange (A := L) Ω).symm)
        (P.mapAlong (f : K →+* Ω) f.injective) := by
  rw [pointBaseChange_apply, Affine.Point.map_eq_cast_mapAlong, AddEquiv.cast_apply,
    AddEquiv.cast_apply, cast_cast]

/-- `pointBaseChange` applies `f` to the coordinates of a point. -/
@[simp]
theorem pointBaseChange_some {x y : K} (h : (W⁄K).toAffine.Nonsingular x y) :
    W.pointBaseChange L f (.some x y h) =
      .some (f x) (f y) ((W.baseChange_baseChange (A := L) Ω).symm ▸
        (W.toAffine.baseChange_nonsingular f.injective x y).mpr h) := by
  rw [pointBaseChange_apply, Affine.Point.map_some, AddEquiv.cast_apply,
    Affine.Point.cast_some (W.baseChange_baseChange (A := L) Ω).symm]

/-- `pointBaseChange` is injective, because `f` is. -/
theorem pointBaseChange_injective : Function.Injective (W.pointBaseChange L f) := by
  rw [pointBaseChange, AddMonoidHom.coe_comp]
  exact (AddEquiv.injective _).comp (Affine.Point.map_injective f)

variable {f} in
/-- `pointBaseChange` is surjective if `f` is. -/
theorem pointBaseChange_surjective (hf : Function.Surjective f) :
    Function.Surjective (W.pointBaseChange L f) := by
  rw [funext (W.pointBaseChange_eq_cast_mapAlong L f)]
  exact (AddEquiv.surjective _).comp
    (Affine.Point.mapAlong_surjective (f : K →+* Ω) f.injective hf)

variable {f} in
/-- `pointBaseChange` is equivariant: it intertwines the maps on points of an `F`-algebra
endomorphism `g` of `K` and an `L`-algebra endomorphism `σ` of `Ω` whenever `f` intertwines `g`
with `σ`. For instance `g ∈ Gal(K/F)` and `σ ∈ Gal(Ω/L)`. -/
theorem pointBaseChange_map {g : K →ₐ[F] K} {σ : Ω →ₐ[L] Ω} (h : ∀ x, f (g x) = σ (f x))
    (P : (W⁄K).toAffine.Point) :
    W.pointBaseChange L f (Affine.Point.map g P) =
      Affine.Point.map σ (W.pointBaseChange L f P) := by
  have hfg : f.comp g = (σ.restrictScalars F).comp f := AlgHom.ext h
  refine (AddEquiv.cast (M := fun V : WeierstrassCurve Ω ↦ V.toAffine.Point)
    (W.baseChange_baseChange (A := L) Ω)).injective ?_
  rw [Affine.Point.cast_baseChange_baseChange_map]
  simp only [pointBaseChange_apply, AddEquiv.cast_apply, cast_cast, cast_eq, Affine.Point.map_map,
    hfg]

end WeierstrassCurve
