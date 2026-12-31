/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic

/-!
# Base change of the bundled coordinate Hopf algebra of `𝔾_m`

`AddMonoidAlgebra.scalarTensorBialgEquiv` identifies `K ⊗[R] R[T;T⁻¹]` with `K[T;T⁻¹]` as
bialgebras. This file bundles the equivalence as an isomorphism in `CommHopfAlgCat K`, and gives the
corresponding isomorphism of group schemes, so that the base change of `𝔾_m` over `R` is `𝔾_m`
over `K`. It is the `𝔾_m` companion of
`TauCeti.AdditiveGroup.coordinateHopfAlgebraBaseChangeIso`.

## Main declarations

* `TauCeti.MultiplicativeGroup.coordinateHopfAlgebraBaseChangeIso`: the isomorphism of coordinate
  Hopf algebras. It sends `1 ⊗ T n` to `T n`
  (`coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_T`), and preserves the unit of a point
  (`baseChangePointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom`).
* `TauCeti.MultiplicativeGroup.groupSchemeBaseChangeIso`: the isomorphism of group schemes.
-/

public section

open CategoryTheory WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.MultiplicativeGroup

universe u w t

section Coordinate

variable (R : Type u) (K : Type max u t) [CommRing R] [CommRing K] [Algebra R K]

/-- **Base change of the coordinate Hopf algebra of `𝔾_m`** along `R → K` is the coordinate Hopf
algebra of `𝔾_m` over `K`. -/
noncomputable abbrev coordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of R R[T;T⁻¹]) ≅
      _root_.CommHopfAlgCat.of K K[T;T⁻¹] :=
  _root_.CommHopfAlgCat.isoMk (AddMonoidAlgebra.scalarTensorBialgEquiv R K (G := ℤ))

/-- The base-change isomorphism of the coordinate Hopf algebra of `𝔾_m` sends `1 ⊗ T n` to `T n`. -/
theorem coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_T (n : ℤ) :
    ((coordinateHopfAlgebraBaseChangeIso.{u, t} R K).hom.hom :
        K ⊗[R] R[T;T⁻¹] →ₐ[K] K[T;T⁻¹]) ((1 : K) ⊗ₜ[R] (LaurentPolynomial.T n : R[T;T⁻¹])) =
      LaurentPolynomial.T n := by
  -- By definition the isomorphism is the bialgebra equivalence `scalarTensorBialgEquiv`, bundled.
  change AddMonoidAlgebra.scalarTensorBialgEquiv R K (G := ℤ)
    ((1 : K) ⊗ₜ[R] (LaurentPolynomial.T n : R[T;T⁻¹])) = LaurentPolynomial.T n
  rw [AddMonoidAlgebra.scalarTensorBialgEquiv_tmul, one_smul, LaurentPolynomial.mapAlgHom_T]

/-- **The base-change isomorphism of `𝔾_m` preserves the unit of a point**: a point of `𝔾_m` over
`K` with values in a `K`-algebra `A`, and the point of `𝔾_m` over `R` that it induces, are the same
unit of `A`. -/
theorem baseChangePointsMulEquiv_comp_coordinateHopfAlgebraBaseChangeIso_hom (A : Type w)
    [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := K[T;T⁻¹]) (CommAlgCat.of K A)) :
    baseChangePointsMulEquiv (toConv (p.ofConv.comp
        ((coordinateHopfAlgebraBaseChangeIso.{u, t} R K).hom.hom :
          K ⊗[R] R[T;T⁻¹] →ₐ[K] K[T;T⁻¹]))) =
      pointsMulEquiv p := by
  ext
  rw [← ofConv_T_one, baseChangePointsMulEquiv_apply, ofConv_toConv, AlgHom.comp_apply,
    coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_T]

end Coordinate

section GroupScheme

variable (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]

/-- **Base change of the group scheme `𝔾_m`** along `R → K` is `𝔾_m` over `K`. -/
noncomputable def groupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
          (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹]))) ≅
      (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of K K[T;T⁻¹])) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (_root_.CommHopfAlgCat.of R R[T;T⁻¹]) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
      (coordinateHopfAlgebraBaseChangeIso.{u, u} R K).symm.op

/-- The base-change isomorphism of group schemes is the comparison of spectra followed by the
spectrum of the base-change isomorphism of coordinate Hopf algebras. -/
theorem groupSchemeBaseChangeIso_def :
    groupSchemeBaseChangeIso R K =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (_root_.CommHopfAlgCat.of R R[T;T⁻¹]) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
          (coordinateHopfAlgebraBaseChangeIso.{u, u} R K).symm.op :=
  (rfl)

end GroupScheme

end TauCeti.MultiplicativeGroup
