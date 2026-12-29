/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.BaseChange

/-!
# Base change of `SO(q_{2n})` for the split form

Let `R → S` be a homomorphism of commutative rings and `n ≥ 1`. The base change to `S` of the
special orthogonal group scheme `SO(q_{2n}) = ker D_q` of the standard split form over `R`
(`TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupScheme`) is that of the standard split form
over `S`. This is the case of the split form in
`TauCeti.QuadraticOrthogonal.map_baseChangeHopfIdeal_dicksonKernelHopfIdeal`, which holds for every
flat-locally split form; it is stated here for the Hopf ideals
`TauCeti.QuadraticOrthogonal.splitDicksonKernelHopfIdeal`, whose definition needs no descent.

## Main declarations

* `TauCeti.QuadraticOrthogonal.map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal`.
* `TauCeti.QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Definition C.2.10 (p. 317), for
  `SO(q) = ker D_q` in even rank.
-/

public section

open CategoryTheory
open scoped TensorProduct
open QuadraticForm (isFlatLocallySplit_splitForm)
open TauCeti.QuadraticForm (splitForm coefficientMatrix_splitForm_map)

namespace TauCeti.QuadraticOrthogonal

universe u v

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n] (S : Type max u v) [CommRing S] [Algebra R S]

/-- **Base change of the Hopf ideal of `SO(q_{2n})`**: the base-change isomorphism of `O(q_{2n})`
carries the base change of the Hopf ideal of `SO(q_{2n})` over `R` onto that over `S`. -/
theorem map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := S) (splitDicksonKernelHopfIdeal R n)).map
        (coordinateHopfAlgebraBaseChangeIso
          (coefficientMatrix_splitForm_map R (2 * n) S)).hom.hom =
      splitDicksonKernelHopfIdeal S n := by
  have h := map_baseChangeHopfIdeal_dicksonKernelHopfIdeal
    isFlatLocallySplit_splitForm (coefficientMatrix_splitForm_map R (2 * n) S)
  rwa [dicksonKernelHopfIdeal_splitForm, dicksonKernelHopfIdeal_splitForm] at h

/-- **Base change of the coordinate Hopf algebra of `SO(q_{2n})`**: its scalar extension along
`R → S` is the coordinate Hopf algebra of `SO(q_{2n})` over `S`. -/
noncomputable def splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := S) (splitDicksonKernelCoordinateHopfAlgebra R n) ≅
      splitDicksonKernelCoordinateHopfAlgebra S n :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq _ _
    (coordinateHopfAlgebraBaseChangeIso (coefficientMatrix_splitForm_map R (2 * n) S))
    (map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal R n S)

/-- The base-change isomorphism of the coordinate Hopf algebra of `SO(q_{2n})` is compatible with
the quotient morphisms from the coordinate Hopf algebras of `O(q_{2n})`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := S)
        (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
          (splitDicksonKernelHopfIdeal R n)) ≫
        (splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso R n S).hom =
      (coordinateHopfAlgebraBaseChangeIso (coefficientMatrix_splitForm_map R (2 * n) S)).hom ≫
        CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra S (2 * n) (splitForm S (2 * n)))
          (splitDicksonKernelHopfIdeal S n) :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom _ _ _
    (map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal R n S)

/-- On pure tensors, the base-change isomorphism of the coordinate Hopf algebra of `SO(q_{2n})` is
that of `GL_{2n}`, followed by restriction of functions. -/
theorem splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom_tmul_mkQuotient (c : S)
    (x : GeneralLinear.coordinateHopfAlgebra R (2 * n)) :
    (splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso R n S).hom.hom
        (c ⊗ₜ[R] (CommHopfAlgCat.mkQuotient _ (splitDicksonKernelHopfIdeal R n)).hom
          ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R (2 * n))
            (definingHopfIdeal R (2 * n) (splitForm R (2 * n)))).hom x)) =
      (CommHopfAlgCat.mkQuotient _ (splitDicksonKernelHopfIdeal S n)).hom
        ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra S (2 * n))
          (definingHopfIdeal S (2 * n) (splitForm S (2 * n)))).hom
            ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso R S (2 * n)).hom.hom
              (c ⊗ₜ[R] x))) := by
  have h := congrArg (fun f ↦ f.hom (c ⊗ₜ[R] (CommHopfAlgCat.mkQuotient
      (GeneralLinear.coordinateHopfAlgebra R (2 * n))
        (definingHopfIdeal R (2 * n) (splitForm R (2 * n)))).hom x))
    (baseChangeMap_mkQuotient_comp_splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom R n S)
  rw [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply,
    CommHopfAlgCat.baseChangeMap_apply_tmul,
    coordinateHopfAlgebraBaseChangeIso_hom_tmul_mkQuotient] at h
  exact h

end TauCeti.QuadraticOrthogonal
