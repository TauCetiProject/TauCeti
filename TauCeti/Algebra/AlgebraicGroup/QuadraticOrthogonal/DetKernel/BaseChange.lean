/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange

/-!
# Base change of the determinant-one subgroup scheme of an orthogonal group scheme

Let `q` be a quadratic form on `Rⁿ` and `q'` a quadratic form on `Kⁿ` for an `R`-algebra `K`, such
that the coefficients of `q` map to those of `q'`. The scalar extension of the coordinate Hopf
algebra of `ker(det) ⊆ O(q)` (`TauCeti.QuadraticOrthogonal.detKernelCoordinateHopfAlgebra`) along
`R → K` is canonically that of `ker(det) ⊆ O(q')`. No flatness assumption is needed.

The Hopf ideal of `ker(det) ⊆ O(q)` is the join of the Hopf ideals of `O(q)` and of `SLₙ`, base
change of Hopf ideals commutes with joins, and both pieces are carried to their counterparts over
`K` by the base-change isomorphism of `GLₙ`.

## Main declarations

* `TauCeti.QuadraticOrthogonal.map_baseChangeHopfIdeal_detKernelHopfIdeal`: the base-changed Hopf
  ideal of `ker(det) ⊆ O(q)` is that of `ker(det) ⊆ O(q')`.
* `TauCeti.QuadraticOrthogonal.detKernelCoordinateHopfAlgebraBaseChangeIso`: the base-change
  isomorphism of coordinate Hopf algebras.
* `TauCeti.QuadraticOrthogonal.detKernelCoordinateHopfAlgebraBaseChangeIso_hom_tmul_mkQuotient`:
  its value on functions restricted from `GLₙ`.
-/

public section

open CategoryTheory
open QuadraticForm (coefficientMatrix)
open scoped TensorProduct

namespace TauCeti.QuadraticOrthogonal

universe u v

variable {R : Type u} {K : Type max u v} [CommRing R] [CommRing K] [Algebra R K] {n : ℕ}
  {q : QuadraticForm R (Fin n → R)} {q' : QuadraticForm K (Fin n → K)}
  (hq : (coefficientMatrix q (Pi.basisFun R (Fin n))).map (algebraMap R K) =
    coefficientMatrix q' (Pi.basisFun K (Fin n)))

include hq in
/-- The general-linear base-change isomorphism carries the base-changed Hopf ideal of
`ker(det) ⊆ O(q)` onto that of `ker(det) ⊆ O(q')`, when the coefficients of `q` map to those of
`q'`. -/
theorem map_baseChangeHopfIdeal_detKernelHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (detKernelHopfIdeal R n q)).map
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom =
      detKernelHopfIdeal K n q' := by
  rw [detKernelHopfIdeal_def, detKernelHopfIdeal_def, CommHopfAlgCat.baseChangeHopfIdeal_sup,
    HopfIdeal.map_sup, map_baseChangeHopfIdeal_definingHopfIdeal hq,
    SpecialLinear.map_baseChangeHopfIdeal_definingHopfIdeal]

/-- **Base change of `ker(det) ⊆ O(q)`**: scalar extension of its coordinate Hopf algebra along
`R → K` is canonically the coordinate Hopf algebra of `ker(det) ⊆ O(q')`, when the coefficients of
`q` map to those of `q'`. -/
noncomputable def detKernelCoordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (detKernelCoordinateHopfAlgebra R n q) ≅
      detKernelCoordinateHopfAlgebra K n q' :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq (detKernelHopfIdeal R n q) (detKernelHopfIdeal K n q')
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n)
    (map_baseChangeHopfIdeal_detKernelHopfIdeal hq)

/-- The base-change isomorphism commutes with the quotient maps from the coordinate Hopf algebras
of `GLₙ` over `R` and over `K`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_detKernelCoordinateHopfAlgebraBaseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K)
          (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
            (detKernelHopfIdeal R n q)) ≫
        (detKernelCoordinateHopfAlgebraBaseChangeIso hq).hom =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom ≫
        CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K n)
          (detKernelHopfIdeal K n q') :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom
    (detKernelHopfIdeal R n q) (detKernelHopfIdeal K n q')
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n)
    (map_baseChangeHopfIdeal_detKernelHopfIdeal hq)

/-- On a pure tensor of a function restricted from `GLₙ`, the base-change isomorphism is the
base-change isomorphism of `GLₙ` followed by restriction. -/
theorem detKernelCoordinateHopfAlgebraBaseChangeIso_hom_tmul_mkQuotient (s : K)
    (x : GeneralLinear.coordinateHopfAlgebra R n) :
    (detKernelCoordinateHopfAlgebraBaseChangeIso hq).hom.hom
        (s ⊗ₜ[R] (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
          (detKernelHopfIdeal R n q)).hom x) =
      (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K n)
        (detKernelHopfIdeal K n q')).hom
          ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K n).hom.hom (s ⊗ₜ[R] x)) := by
  have h := congrArg (fun f ↦ f.hom (s ⊗ₜ[R] x))
    (baseChangeMap_mkQuotient_comp_detKernelCoordinateHopfAlgebraBaseChangeIso_hom hq)
  rw [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply,
    CommHopfAlgCat.baseChangeMap_apply_tmul] at h
  exact h

end TauCeti.QuadraticOrthogonal
