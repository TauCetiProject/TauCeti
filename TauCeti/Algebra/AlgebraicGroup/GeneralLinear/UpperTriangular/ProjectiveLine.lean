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
is the upper-triangular Borel subgroup `B`, the stabilizer of the line `k e₀` of `k²`. Over an
algebraically closed field, the representation of `GL_(n+2)/P_({0}ᶜ)` by projective space
(`GeneralLinear.standardWeightComplZeroIsoProjectiveOrbitPoints`) specializes to the
representation of `GL₂/B` by the projective line `ℙ¹ = P(k²)`, which is proper over `k`.

Since `B` is a Borel subgroup, the characterization of parabolic subgroups by properness holds
for `GL₂`: given a projective orbit scheme representing `GL₂/H` for a smooth closed subgroup
`H`, that scheme is proper over `k` exactly when `H` is parabolic. Such a presentation always
exists by `HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints`. In
characteristic zero the smoothness hypothesis on `H` is not needed.

These results adapt those of `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine`
from `SL₂` to `GL₂`: the representation of the Borel quotient by `ℙ¹`, its scheme-level
projection, and the two properness–parabolicity equivalences.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear.UpperTriangular` namespace.

* `fppfHomogeneousQuotientIsoProjectiveOrbitPoints`: `GL₂/B` is represented by the projective
  line.
* `projectiveOrbitQuotientProjection_fppfHomogeneousQuotientIsoProjectiveOrbitPoints`: the
  associated quotient projection of schemes is the orbit map of `[e₀]`.
* `isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed`: given a projective orbit
  presentation of `GL₂/H` for a smooth closed subgroup `H`, the orbit scheme is proper exactly
  when `H` is parabolic.
* `isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero`: the same for every
  closed subgroup in characteristic zero.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 7.19 and Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.GeneralLinear.UpperTriangular

universe u

attribute [local instance] standardComodule

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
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
/-- **`GL₂/B` is the projective line.** Over an algebraically closed field, the fppf homogeneous
quotient of `GL₂` by its upper-triangular subgroup is isomorphic to the sheaf of points of the
projective orbit scheme of `[e₀]`, which is all of `ℙ¹ = P(k²)` by `isIso_projectiveOrbitι`. It is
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
  -- Transport the rank-`(n + 2)` projection law along the equality of Hopf ideals.
  have key : ∀ {I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k 2)}
      (h : I = weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin 1)))),
      CommHopfAlgCat.fppfHomogeneousQuotientProjection _ I ≫
          (eqToIso (congrArg (CommHopfAlgCat.fppfHomogeneousQuotient _) h) ≪≫
            standardWeightComplZeroIsoProjectiveOrbitPoints k 0).hom.hom =
        Comodule.toProjectiveOrbitPoints (H := GeneralLinear.coordinateHopfAlgebra k 2)
          (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
    rintro _ rfl
    simp
  exact key (definingHopfIdeal_two_eq k)

variable (k) in
/-- The quotient projection of schemes `GL₂ ⟶ ℙ¹` attached to the representing isomorphism of
`GL₂/B` is the orbit map of `[e₀]`. -/
@[simp]
theorem projectiveOrbitQuotientProjection_fppfHomogeneousQuotientIsoProjectiveOrbitPoints :
    Comodule.projectiveOrbitQuotientProjection (UpperTriangular.definingHopfIdeal k 2)
        (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
        (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) =
      Comodule.toProjectiveOrbit (H := GeneralLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
  -- Both sides are determined by their composites with the projection on sheaves of points.
  have h : CommHopfAlgCat.representedQuotientProjection _ _
      (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) =
      Over.homMk (Comodule.toProjectiveOrbit (H := GeneralLinear.coordinateHopfAlgebra k 2)
          (Pi.single 0 1 : Fin 2 → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one))
        (Comodule.toProjectiveOrbit_projectiveOrbitToSpec _ _) :=
    (CommHopfAlgCat.specPointsHomEquiv _ _).injective <| by
      rw [CommHopfAlgCat.specPointsHomEquiv_representedQuotientProjection,
        Comodule.specPointsHomEquiv_toProjectiveOrbit,
        fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom]
  rw [Comodule.projectiveOrbitQuotientProjection_def, h]
  rfl

variable {M : Type u} [AddCommGroup M] [Module k M]
  [Comodule k (GeneralLinear.coordinateHopfAlgebra k 2) M] [Module.Finite k M]

/-- **Proper is parabolic for `GL₂`.** Over an algebraically closed field, let `H` be a smooth
closed subgroup of `GL₂`, cut out by `I`. Given an isomorphism `e` from the fppf quotient `GL₂/H`
to the points of a projective orbit scheme, that orbit scheme is proper over `k` exactly when `H`
is parabolic. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k 2))
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2)) I).obj)
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (GeneralLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := GeneralLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := GeneralLinear.coordinateHopfAlgebra k 2) m hm) ↔
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2)) I := by
  let _ : IsReduced (GeneralLinear.coordinateHopfAlgebra k 2) := isReduced_of_smooth k _
  have := isProper_projectiveOrbitToSpec (k := k) (Pi.single 0 1 : Fin 2 → k)
    (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
  exact (isBorelOverAlgClosed_definingHopfIdeal k 2
    ).isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
    (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) I hI e

/-- **Proper is parabolic for `GL₂` in characteristic zero.** Over an algebraically closed field
of characteristic zero, let `H` be any closed subgroup of `GL₂`, cut out by `I`. Given an
isomorphism `e` from the fppf quotient `GL₂/H` to the points of a projective orbit scheme, that
orbit scheme is proper over `k` exactly when `H` is parabolic. Cartier's theorem supplies the
smoothness of `H`. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero [CharZero k]
    (I : HopfIdeal k (GeneralLinear.coordinateHopfAlgebra k 2))
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (GeneralLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := GeneralLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := GeneralLinear.coordinateHopfAlgebra k 2) m hm) ↔
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k 2)) I :=
  isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed I
    (smoothCommHopfAlgProperty_of_charZero k _) e

end TauCeti.GeneralLinear.UpperTriangular
