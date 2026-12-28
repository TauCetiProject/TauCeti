/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Picard.BaseChange
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.RationalPoint

/-!
# Galois descent for line bundles on a Weierstrass curve

Let `W` be a Weierstrass curve over a field `F`, with projective model `E`, and let `K / F` be a
Galois extension, possibly infinite, such as a separable closure of `F`. An automorphism
`σ ∈ Gal(K/F)` acts on the projective model `E_K` of `W⁄K` over `E`, by the morphism
`WeierstrassCurve.projModelHomOfAlgHom` over `Spec σ`, and hence on `Pic(E_K)`.

**A line-bundle class on `E_K` is the pullback of a class on `E` exactly when it is fixed by
`Gal(K/F)`** (`WeierstrassCurve.mem_range_pullback_projModelBaseChange_iff_fixed`). Since pullback
is injective (`WeierstrassCurve.pullback_projModelBaseChange_injective`), this is the isomorphism
`Pic(E) ≅ Pic(E_K)^{Gal(K/F)}`. It holds because `E` has a rational point, the point at infinity,
and `W` need not be elliptic.

For an elliptic curve the invariant classes are explicit. In the coordinates
`Pic(E_K) ≅ ℤ × W(K)`, the group `Gal(K/F)` acts trivially on degrees and by its usual action on
points, so a class is fixed by `σ` exactly when its point is
(`WeierstrassCurve.pullback_projModelHomOfAlgHom_eq_self_iff`). Hence `Pic(E_K)^{Gal(K/F)}`
consists of the classes whose point is defined over `F`
(`WeierstrassCurve.forall_pullback_projModelHomOfAlgHom_eq_self_iff`).

## References

* B. Poonen, *Rational points on varieties*, Exercise 6.10.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.3 and III.3.4.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

section Invariant

variable {F : Type*} [CommRing F] {K : Type u} [Field K] [Algebra F K] (W : WeierstrassCurve F)
  [(W⁄K).IsElliptic]

open scoped Classical in
/-- **A line-bundle class on `E_K` is fixed by `σ` exactly when its point is.** -/
theorem pullback_projModelHomOfAlgHom_eq_self_iff (σ : K →ₐ[F] K)
    {c : LineBundleClass (W⁄K).projModel} :
    LineBundleClass.pullback (W.projModelHomOfAlgHom σ) c = c ↔
      Affine.Point.map σ ((W⁄K).projModelPicardAddEquiv (.ofMul c)).2 =
        ((W⁄K).projModelPicardAddEquiv (.ofMul c)).2 := by
  rw [← (Additive.ofMul (α := LineBundleClass (W⁄K).projModel)).injective.eq_iff,
    ← (W⁄K).projModelPicardAddEquiv.injective.eq_iff,
    projModelPicardAddEquiv_pullback_projModelHomOfAlgHom, Prod.ext_iff]
  simp only [true_and]

end Invariant

/-- **Classes pulled back from the base are invariant.** For a curve `W` over a ring `F` and
`σ : K →ₐ[F] L`, pullback along the morphism `E_L ⟶ E_K` over `Spec σ` sends the pullback to `E_K`
of a class on `E` to its pullback to `E_L`. For `K = L` this says that the pullback of a class to
`E_K` is fixed by every `σ`. -/
@[simp]
theorem pullback_projModelHomOfAlgHom_pullback_projModelBaseChange {F K L : Type u} [CommRing F]
    [Field K] [Field L] [Algebra F K] [Algebra F L] (W : WeierstrassCurve F) (σ : K →ₐ[F] L)
    (a : LineBundleClass W.projModel) :
    LineBundleClass.pullback (W.projModelHomOfAlgHom σ)
        (LineBundleClass.pullback (W.projModelBaseChange (algebraMap F K)) a) =
      LineBundleClass.pullback (W.projModelBaseChange (algebraMap F L)) a :=
  (LineBundleClass.pullback_comp _ _ a).trans
    (congrArg (LineBundleClass.pullback · a) (W.projModelHomOfAlgHom_projModelBaseChange σ))

open scoped Classical in
/-- **The Galois-invariant classes on an elliptic curve are those of rational points.** Let `W` be
an elliptic curve over `F` and `K / F` a Galois extension, possibly infinite. A line-bundle class on
`E_K` with coordinates `(d, P)` is fixed by `Gal(K/F)` exactly when `P` is a point of `W` over `F`,
since `Gal(K/F)` acts by `(d, P) ↦ (d, σ P)`. -/
theorem forall_pullback_projModelHomOfAlgHom_eq_self_iff {F : Type*} [Field F] {K : Type u}
    [Field K] [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic] [IsGalois F K]
    {c : LineBundleClass (W⁄K).projModel} :
    (∀ σ : Gal(K/F), LineBundleClass.pullback (W.projModelHomOfAlgHom σ.toAlgHom) c = c) ↔
      ((W⁄K).projModelPicardAddEquiv (.ofMul c)).2 ∈
        Set.range (Affine.Point.mapAlong (W := W) (algebraMap F K) (algebraMap F K).injective) := by
  simp only [pullback_projModelHomOfAlgHom_eq_self_iff, Affine.Point.mem_range_mapAlong_iff_fixed]

/-- **Galois descent for line bundles on a Weierstrass curve.** Let `W` be a Weierstrass curve over
`F`, elliptic or not, and `K / F` a Galois extension, possibly infinite. A line-bundle class on
`E_K` is the pullback of a class on `E` exactly when every `σ ∈ Gal(K/F)` fixes it. -/
theorem mem_range_pullback_projModelBaseChange_iff_fixed {F K : Type u} [Field F] [Field K]
    [Algebra F K] (W : WeierstrassCurve F) [IsGalois F K]
    {c : LineBundleClass (W⁄K).projModel} :
    c ∈ Set.range (LineBundleClass.pullback (W.projModelBaseChange (algebraMap F K))) ↔
      ∀ σ : Gal(K/F), LineBundleClass.pullback (W.projModelHomOfAlgHom σ.toAlgHom) c = c := by
  have := W.isProper_projModelOver
  have := W.geometricallyIntegral_projModelOver
  exact mem_range_pullback_iff_of_isPullback_of_section W.projModelOver K W.projModelZero
    W.projModelZero_projModelOver (W.isPullback_projModelBaseChange (algebraMap F K))
    (fun σ ↦ W.projModelHomOfAlgHom_projModelBaseChange σ.toAlgHom)
    (fun σ ↦ W.projModelHomOfAlgHom_projModelOver σ.toAlgHom)

end WeierstrassCurve
