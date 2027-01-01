/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.AbelJacobiBaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.GenusOne.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation

/-!
# The Jacobian of a Weierstrass elliptic curve

Let `W` be an elliptic Weierstrass curve over a field `K`. Its projective model `projModel W` is a
smooth proper geometrically connected curve of genus one, pointed at the origin `O`. The
Abel–Jacobi morphism `a : projModel W ⟶ Jac (projModel W)`, `P ↦ 𝒪(P − O)`, is therefore an
isomorphism of schemes. Transporting the identity of the abelian variety `W.toAbelianVariety`
along this isomorphism produces a unique isomorphism of abelian varieties
`Jac (projModel W) ≅ W.toAbelianVariety`.

## Main declarations

* `WeierstrassCurve.projModelAbelJacobi`: the Abel–Jacobi morphism of `projModel W` pointed at
  the origin;
* `WeierstrassCurve.isIso_projModelAbelJacobi`: this morphism is an isomorphism;
* `WeierstrassCurve.jacobianIsoToAbelianVariety`: the isomorphism of abelian varieties
  `Jac (projModel W) ≅ W.toAbelianVariety`;
* `WeierstrassCurve.projModelAbelJacobi_comp_jacobianIsoToAbelianVariety_hom`: the isomorphism
  carries Abel–Jacobi to the identity of the elliptic curve.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, Propositions 2.1 and 2.3.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Chapter III, Proposition 3.4.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.AlgebraicGeometry AbelianVariety AbelianVariety.Hom

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- **The Abel–Jacobi morphism of a Weierstrass elliptic curve.** The morphism
`projModel W ⟶ Jac (projModel W)` sending a point `P` to the class of `𝒪(P − O)`. -/
def projModelAbelJacobi :
    Over.mk (W.projModel ↘ Spec (.of K)) ⟶
      (jacobian (W.projModel ↘ Spec (.of K))).toOver :=
  abelJacobi (W.projModel ↘ Spec (.of K)) W.projModelZero_over
    (jacobianRepresentableBy (W.projModel ↘ Spec (.of K)))

/-- For an elliptic Weierstrass curve `W` over a field `K`, the Abel–Jacobi morphism pointed at
the origin is an isomorphism of schemes over `Spec K`, since `projModel W` has genus one. -/
instance isIso_projModelAbelJacobi : IsIso W.projModelAbelJacobi := by
  have : LocallyOfFiniteType
      (jacobian (W.projModel ↘ Spec (.of K))).toOver.hom := by
    rw [jacobian_toOver]
    infer_instance
  have hcohomology :
      Module.finrank K
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial W.projModel).obj 1) = 1 := by
    rw [← Scheme.genus_def]
    exact W.genus_projModel
  have : IsIso W.projModelAbelJacobi.left :=
    isIso_abelJacobi_of_genus_eq_one_of_locallyOfFiniteType W.projModel W.projModelZero_over
      (jacobianRepresentableBy (W.projModel ↘ Spec (.of K))) hcohomology
  exact Over.isIso_of_isIso_left W.projModelAbelJacobi

/-- For an elliptic Weierstrass curve `W` over a field `K`, the pointed identification of the
projective model with `W.toAbelianVariety` has the Albanese property. -/
theorem isAlbanese_projModelOverIsoToAbelianVariety :
    IsAlbanese (basePoint W.projModelZero_over (𝟙_ (Over (Spec (.of K)))))
      W.projModelOverIsoToAbelianVariety.hom :=
  isAlbanese_of_isIso _ W.basePoint_comp_projModelOverIsoToAbelianVariety_hom

/-- **The Jacobian of a Weierstrass elliptic curve is the elliptic curve.** The unique
isomorphism of abelian varieties `Jac (projModel W) ≅ W.toAbelianVariety` carrying the
Abel–Jacobi morphism pointed at the origin to the identity of the elliptic curve. -/
def jacobianIsoToAbelianVariety :
    jacobian (W.projModel ↘ Spec (.of K)) ≅ W.toAbelianVariety :=
  (isAlbanese_abelJacobi_jacobian (W.projModel ↘ Spec (.of K)) W.projModelZero_over).uniqueUpToIso
    W.isAlbanese_projModelOverIsoToAbelianVariety

/-- For an elliptic Weierstrass curve `W` over a field `K`, the comparison isomorphism carries
Abel–Jacobi to the identity of the elliptic curve. -/
@[reassoc (attr := simp)]
theorem projModelAbelJacobi_comp_jacobianIsoToAbelianVariety_hom :
    W.projModelAbelJacobi ≫ toOverHom W.jacobianIsoToAbelianVariety.hom =
      W.projModelOverIsoToAbelianVariety.hom :=
  (isAlbanese_abelJacobi_jacobian (W.projModel ↘ Spec (.of K))
      W.projModelZero_over).comp_uniqueUpToIso_hom
    W.isAlbanese_projModelOverIsoToAbelianVariety

/-- For an elliptic Weierstrass curve `W` over a field `K`, the inverse comparison carries the
identity of the elliptic curve to Abel–Jacobi. -/
@[reassoc (attr := simp)]
theorem projModelOverIsoToAbelianVariety_hom_comp_jacobianIsoToAbelianVariety_inv :
    W.projModelOverIsoToAbelianVariety.hom ≫ toOverHom W.jacobianIsoToAbelianVariety.inv =
      W.projModelAbelJacobi :=
  (isAlbanese_abelJacobi_jacobian (W.projModel ↘ Spec (.of K))
      W.projModelZero_over).comp_uniqueUpToIso_inv
    W.isAlbanese_projModelOverIsoToAbelianVariety

/-- For an elliptic Weierstrass curve `W` over a field `K`, if a homomorphism `φ` of abelian
varieties carries Abel–Jacobi to the identity of the elliptic curve (`hφ`), then `φ` is the
comparison isomorphism `jacobianIsoToAbelianVariety`. -/
theorem eq_jacobianIsoToAbelianVariety_hom
    {φ : jacobian (W.projModel ↘ Spec (.of K)) ⟶ W.toAbelianVariety}
    (hφ : W.projModelAbelJacobi ≫ toOverHom φ = W.projModelOverIsoToAbelianVariety.hom) :
    φ = W.jacobianIsoToAbelianVariety.hom :=
  (isAlbanese_abelJacobi_jacobian (W.projModel ↘ Spec (.of K))
      W.projModelZero_over).eq_uniqueUpToIso_hom
    W.isAlbanese_projModelOverIsoToAbelianVariety hφ

/-- The Abel–Jacobi morphism of the projective model of `W` is the general Abel–Jacobi morphism
into the Jacobian, pointed at the origin. -/
theorem projModelAbelJacobi_def :
    W.projModelAbelJacobi =
      abelJacobi (W.projModel ↘ Spec (.of K)) W.projModelZero_over
        (jacobianRepresentableBy (W.projModel ↘ Spec (.of K))) :=
  (rfl)

end WeierstrassCurve
