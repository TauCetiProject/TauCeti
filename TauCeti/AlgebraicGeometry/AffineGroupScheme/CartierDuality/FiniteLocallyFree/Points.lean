/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points

/-!
# Points of finite locally free commutative group schemes

Let `G` be a finite locally free commutative affine group scheme over a commutative ring `R`, with
coordinate Hopf algebra `H_G`
(`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra`).
For an `R`-algebra `A`, the points `Spec A ⟶ G` over `Spec R` are the convolution points
`H_G → A`, as groups (`schemePointsMulEquiv`), naturally in `A`
(`schemePointsMulEquiv_naturality`). This is
`TauCeti.GroupScheme.algebraPointsFunctorIsoPointsFunctor` for the isomorphism
`hopfSpecCoordinateHopfAlgebraGrpIso` between the Hopf spectrum of `H_G` and `G`. The coordinate
Hopf algebra of `G` is not definitionally the one of its underlying affine group scheme, so this is
not literally `TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R]
  (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))

/-- **Points of `G` in `Spec A` are convolution points.** Morphisms `Spec A ⟶ G` over `Spec R` are
the `R`-algebra maps from the coordinate Hopf algebra of `G` to `A`, and the group law of `G`
corresponds to convolution. -/
noncomputable def schemePointsMulEquiv (A : CommAlgCat.{u} R) :
    ((algSpec (CommRingCat.of R)).obj (op A) ⟶ G.obj.obj.X) ≃*
      WithConv (coordinateHopfAlgebra R G →ₐ[R] A) :=
  ((GroupScheme.algebraPointsFunctorIsoPointsFunctor R
    (hopfSpecCoordinateHopfAlgebraGrpIso R G)).app A).groupIsoToMulEquiv

/-- A point `x : Spec A ⟶ G` is read as a convolution point by passing to the Hopf spectrum of the
coordinate Hopf algebra and applying `Spec.mapMulEquiv`. -/
lemma schemePointsMulEquiv_apply (A : CommAlgCat.{u} R)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ G.obj.obj.X) :
    schemePointsMulEquiv G A x =
      Spec.mapMulEquiv.symm (x ≫ (hopfSpecCoordinateHopfAlgebraGrpIso R G).inv.hom.hom) :=
  GroupScheme.algebraPointsFunctorIsoPointsFunctor_hom_app_apply R _ A x

/-- A convolution point `p : H_G → A` gives the point `Spec A ⟶ G` obtained from
`Spec.mapMulEquiv` and the comparison of the Hopf spectrum of the coordinate Hopf algebra
with `G`. -/
lemma schemePointsMulEquiv_symm_apply (A : CommAlgCat.{u} R)
    (p : WithConv (coordinateHopfAlgebra R G →ₐ[R] A)) :
    (schemePointsMulEquiv G A).symm p =
      Spec.mapMulEquiv p ≫ (hopfSpecCoordinateHopfAlgebraGrpIso R G).hom.hom.hom :=
  GroupScheme.algebraPointsFunctorIsoPointsFunctor_inv_app_apply R _ A p

/-- `schemePointsMulEquiv` is natural in the algebra: restricting a point along
`Spec B ⟶ Spec A` composes its convolution point with `f : A ⟶ B`. -/
lemma schemePointsMulEquiv_naturality {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ G.obj.obj.X) :
    schemePointsMulEquiv G B ((algSpec (CommRingCat.of R)).map f.op ≫ x) =
      AlgHom.mapValue f.hom (schemePointsMulEquiv G A x) := by
  rw [← HopfAlgebra.pointsFunctor_map_eq_mapValue]
  -- This is the naturality of the isomorphism whose components are `schemePointsMulEquiv`: the
  -- map of `GroupScheme.algebraPointsFunctor` is precomposition with the spectrum map, and the
  -- evaluation of a composite in `GrpCat` is the composite of evaluations, by definition.
  exact ConcreteCategory.congr_hom ((GroupScheme.algebraPointsFunctorIsoPointsFunctor R
    (hopfSpecCoordinateHopfAlgebraGrpIso R G)).hom.naturality f) x

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
