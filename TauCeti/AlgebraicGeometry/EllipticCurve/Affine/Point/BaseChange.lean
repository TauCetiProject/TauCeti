/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong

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

* `WeierstrassCurve.pointBaseChange_injective`, `WeierstrassCurve.pointBaseChange_surjective`: it
  is injective, and surjective if `f` is.
* `WeierstrassCurve.pointBaseChange_map`: it is Galois-equivariant.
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
  have hmap : Function.Surjective (Affine.Point.map (W' := W) f) := by
    rw [funext (Affine.Point.map_eq_cast_mapAlong f)]
    exact (cast_bijective _).2.comp
      (Affine.Point.mapAlong_surjective (f : K →+* Ω) f.injective hf)
  rw [pointBaseChange, AddMonoidHom.coe_comp]
  exact (AddEquiv.surjective _).comp hmap

variable {f} in
/-- `pointBaseChange` is Galois-equivariant: it intertwines `g ∈ Gal(K/F)` with `σ ∈ Gal(Ω/L)`
whenever `f` does. -/
theorem pointBaseChange_map {g : K ≃ₐ[F] K} {σ : Ω ≃ₐ[L] Ω} (h : ∀ x, f (g x) = σ (f x))
    (P : (W⁄K).toAffine.Point) :
    W.pointBaseChange L f (Affine.Point.map g.toAlgHom P) =
      Affine.Point.map σ.toAlgHom (W.pointBaseChange L f P) := by
  rcases P with _ | ⟨x, y, hP⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · simp [Affine.Point.map_some, h]

end WeierstrassCurve
