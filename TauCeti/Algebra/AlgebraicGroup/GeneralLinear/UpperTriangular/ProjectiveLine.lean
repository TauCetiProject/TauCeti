/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.ProjectiveSpace
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# The flag variety of `GL₂` is the projective line

For `GL₂` the Levi label `{0}ᶜ ⊆ Fin 1` is empty, so the maximal standard parabolic `P_({0}ᶜ)`
is the upper-triangular Borel subgroup `B`, the stabilizer of the line `k e₀` of `k²`. The
representation of `GL_(n+2)/P_({0}ᶜ)` by the orbit scheme of `[e₀]`
(`GeneralLinear.standardWeightComplZeroIsoProjectiveOrbitPoints`) specializes to the
representation of `GL₂/B` by the orbit scheme of `[e₀]` in `P(k²)`. Over an algebraically closed
field this is the whole projective line `ℙ¹ = P(k²)`, which is proper over `k`.

By the general criterion `TauCeti.HopfIdeal.isProper_overHom_iff_isParabolicOverAlgClosed`
applied to the reduced group `GL₂` over an algebraically closed field `k`, every scheme representing
`GL₂/H` for a smooth closed subgroup `H` is proper over `k` exactly when `H` is parabolic. In
characteristic zero every closed subgroup is smooth, so the smoothness hypothesis on `H` is not
needed.

The representation of the Borel quotient by `ℙ¹`, its scheme-level projection, and the
characteristic-zero equivalence adapt the corresponding results of
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine` from `SL₂` to `GL₂`.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear.UpperTriangular` namespace.

* `fppfHomogeneousQuotientIsoProjectiveOrbitPoints`: `GL₂/B` is represented by the projective
  line, for `k` algebraically closed, and by the orbit scheme of `[e₀]` in general.
* `projectiveOrbitQuotientProjection_fppfHomogeneousQuotientIsoProjectiveOrbitPoints`: the
  associated quotient projection of schemes is the orbit map of `[e₀]`.
* `isProper_overHom_iff_isParabolicOverAlgClosed_of_charZero`: over an algebraically closed field of
  characteristic zero, given a scheme presentation of `GL₂/H` for a closed subgroup `H`, the
  representing scheme is proper exactly when `H` is parabolic.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 7.19 and Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.GeneralLinear.UpperTriangular

universe u

attribute [local instance] standardComodule

variable {k : Type u} [Field k]

variable (k) in
/-- For `GL₂` the upper-triangular subgroup is the maximal standard parabolic `P_({0}ᶜ)`: both are
the stabilizer of the line `k e₀`. -/
private theorem definingHopfIdeal_two_eq :
    UpperTriangular.definingHopfIdeal k 2 =
      weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin 1))) :=
  (stabilizerHopfIdeal_span_single_eq_definingHopfIdeal k).symm.trans
    (stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero
      (n := 0) k)

variable (k) in
/-- **`GL₂/B` is represented by the orbit scheme of the line `[e₀]`.** Over a field, the fppf
homogeneous quotient of `GL₂` by its upper-triangular subgroup is isomorphic to the sheaf of points
of the projective orbit scheme of `[e₀]`. If the field is algebraically closed, this scheme is all
of `ℙ¹ = P(k²)` by `isIso_projectiveOrbitι`. The isomorphism is
`standardWeightComplZeroIsoProjectiveOrbitPoints` in rank two, transported along the equality of
`B` with `P_({0}ᶜ)`. -/
noncomputable def fppfHomogeneousQuotientIsoProjectiveOrbitPoints :
    CommHopfAlgCat.fppfHomogeneousQuotient (GeneralLinear.coordinateHopfAlgebra k 2)
        (UpperTriangular.definingHopfIdeal k 2) ≅
      Comodule.projectiveOrbitPointsSheaf (H := GeneralLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) :=
  eqToIso (congrArg (CommHopfAlgCat.fppfHomogeneousQuotient _) (definingHopfIdeal_two_eq k)) ≪≫
    standardWeightComplZeroIsoProjectiveOrbitPoints k 0

variable (k) in
/-- The representing isomorphism of `GL₂/B` restricts to the orbit map of `[e₀]` along the
projection `GL₂ ⟶ GL₂/B`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (GeneralLinear.coordinateHopfAlgebra k 2)
        (UpperTriangular.definingHopfIdeal k 2) ≫
        (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := GeneralLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
  rw [fppfHomogeneousQuotientIsoProjectiveOrbitPoints,
    CommHopfAlgCat.fppfHomogeneousQuotientProjection_comp_eqToIso_trans_hom _
      (definingHopfIdeal_two_eq k),
    fppfHomogeneousQuotientProjection_comp_standardWeightComplZeroIsoProjectiveOrbitPoints_hom]

variable (k) in
/-- The quotient projection of schemes from `GL₂` to the orbit scheme of `[e₀]`, attached to the
representing isomorphism of `GL₂/B`, is the orbit map of `[e₀]`. -/
@[simp]
theorem projectiveOrbitQuotientProjection_fppfHomogeneousQuotientIsoProjectiveOrbitPoints :
    Comodule.projectiveOrbitQuotientProjection (UpperTriangular.definingHopfIdeal k 2)
        (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
        (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) =
      Comodule.toProjectiveOrbit (H := GeneralLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) :=
  Comodule.projectiveOrbitQuotientProjection_eq_of_comp_hom _ _ _ _
    (fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom k)

variable {X : Over (Spec (CommRingCat.of k))}

/-- **Proper is parabolic for `GL₂` in characteristic zero.** Over an algebraically closed field
of characteristic zero, let `H` be any closed subgroup of `GL₂`, cut out by `I`. Every scheme
representing the fppf quotient `GL₂/H` is proper over `k` exactly when `H` is parabolic.
Cartier's theorem supplies the smoothness of `H`. -/
theorem isProper_overHom_iff_isParabolicOverAlgClosed_of_charZero [IsAlgClosed k] [CharZero k]
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k 2))
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (GeneralLinear.coordinateHopfAlgebra k 2) I ≅
      CommAlgCat.pointsSheaf X) :
    IsProper X.hom ↔ HopfIdeal.IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2)) I :=
  let _ : IsReduced (GeneralLinear.coordinateHopfAlgebra k 2) := isReduced_of_smooth k _
  HopfIdeal.isProper_overHom_iff_isParabolicOverAlgClosed
    (G := FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2))
    I (smoothCommHopfAlgProperty_of_charZero k _) e

end TauCeti.GeneralLinear.UpperTriangular
