/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.ProjectiveOrbit
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Functoriality
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected

/-!
# `GL_(n+2)/P_({0}ᶜ)` is projective space

For the first standard basis vector `e₀` of `k^(n+2)`, the scheme-theoretic stabilizer of the
line `k e₀` is the maximal standard parabolic `P_J` of `GL_(n+2)` whose Levi label `J = {0}ᶜ`
omits only the first simple reflection
(`stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero`).
Over an algebraically closed field the orbit scheme of `[e₀]` represents the homogeneous quotient
of `GL_(n+2)` by the stabilizer of `k e₀`, and it is the whole projective space
`ℙ^(n+1) = P(k^(n+2))` (`isIso_projectiveOrbitι`). So `GL_(n+2)/P_({0}ᶜ)` is represented by
`ℙ^(n+1)` and is proper over `k`, as is `GL_(n+2)/H` for every closed subgroup `H ⊇ P_({0}ᶜ)`.

This follows the special-linear construction of
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.ProjectiveLine`, which identifies `SL₂/B` with
the projective line; here `GL_(n+2)` and the maximal parabolic `P_({0}ᶜ)` take the places of `SL₂`
and its Borel subgroup.

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `standardWeightComplZeroIsoProjectiveOrbitPoints`: `GL_(n+2)/P_({0}ᶜ)` is represented by the
  orbit scheme of `[e₀]`, which is all of `ℙ^(n+1)`.
* `projectiveOrbitQuotientProjection_standardWeightComplZeroIsoProjectiveOrbitPoints`: the
  associated quotient projection of schemes is the orbit map of `[e₀]`.
* `isProper_projectiveOrbitToSpec_of_le_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero`:
  given a projective orbit scheme representing `GL_(n+2)/H` for a closed subgroup
  `H ⊇ P_({0}ᶜ)`, that scheme is proper over `k`. Such a presentation always exists by
  `HopfIdeal.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 7.19 and Example 17.18.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3 and §30.1.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.GeneralLinear

universe u

attribute [local instance] standardComodule

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

variable (k n) in
/-- **`GL_(n+2)/P_({0}ᶜ)` is represented by projective space.** Over an algebraically closed
field, the fppf homogeneous quotient of `GL_(n+2)` by the maximal standard parabolic omitting the
first simple reflection is isomorphic to the sheaf of points of the projective orbit scheme of
`[e₀]`, which is all of `ℙ^(n+1) = P(k^(n+2))` by `isIso_projectiveOrbitι`. It is the
line-stabilizer isomorphism `Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints`, transported along
`stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero`. -/
noncomputable def standardWeightComplZeroIsoProjectiveOrbitPoints :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 2))
        (weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1))))) ≅
      Comodule.projectiveOrbitPointsSheaf (H := coordinateHopfAlgebra k (n + 2))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) :=
  let _ : IsReduced (coordinateHopfAlgebra k (n + 2)) := isReduced_of_smooth k _
  eqToIso (congrArg (CommHopfAlgCat.fppfHomogeneousQuotient _)
      (stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero
        k).symm) ≪≫
    Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints _
      (IsUnit.isUnimodular_pi (i := 0) isUnit_one)

variable (k n) in
/-- The representing isomorphism of `GL_(n+2)/P_({0}ᶜ)` restricts to the orbit map of `[e₀]`
along the projection `GL_(n+2) ⟶ GL_(n+2)/P_({0}ᶜ)`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_standardWeightComplZeroIsoProjectiveOrbitPoints_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (coordinateHopfAlgebra k (n + 2))
        (weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1))))) ≫
        (standardWeightComplZeroIsoProjectiveOrbitPoints k n).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := coordinateHopfAlgebra k (n + 2))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
  let _ : IsReduced (coordinateHopfAlgebra k (n + 2)) := isReduced_of_smooth k _
  -- Transport the line-stabilizer projection law along the equality of Hopf ideals.
  have key : ∀ {I : HopfIdeal k (coordinateHopfAlgebra k (n + 2))}
      (h : I = (k ∙ (Pi.single 0 1 : Fin (n + 2) → k)).stabilizerHopfIdeal _),
      CommHopfAlgCat.fppfHomogeneousQuotientProjection _ I ≫
          (eqToIso (congrArg (CommHopfAlgCat.fppfHomogeneousQuotient _) h) ≪≫
            Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints _
              (IsUnit.isUnimodular_pi (i := 0) isUnit_one)).hom.hom =
        Comodule.toProjectiveOrbitPoints (H := coordinateHopfAlgebra k (n + 2))
          (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
    rintro _ rfl
    simp
  exact key
    (stabilizerHopfIdeal_span_single_eq_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero
      k).symm

variable (k n) in
/-- The quotient projection of schemes `GL_(n+2) ⟶ ℙ^(n+1)` attached to the representing
isomorphism of `GL_(n+2)/P_({0}ᶜ)` is the orbit map of `[e₀]`. -/
@[simp]
theorem projectiveOrbitQuotientProjection_standardWeightComplZeroIsoProjectiveOrbitPoints :
    Comodule.projectiveOrbitQuotientProjection
        (weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1)))))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
        (standardWeightComplZeroIsoProjectiveOrbitPoints k n) =
      Comodule.toProjectiveOrbit (H := coordinateHopfAlgebra k (n + 2))
        (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one) := by
  -- Both sides are determined by their composites with the projection on sheaves of points.
  have h : CommHopfAlgCat.representedQuotientProjection _ _
      (standardWeightComplZeroIsoProjectiveOrbitPoints k n) =
      Over.homMk (Comodule.toProjectiveOrbit (H := coordinateHopfAlgebra k (n + 2))
          (Pi.single 0 1 : Fin (n + 2) → k) (IsUnit.isUnimodular_pi (i := 0) isUnit_one))
        (Comodule.toProjectiveOrbit_projectiveOrbitToSpec _ _) :=
    (CommHopfAlgCat.specPointsHomEquiv _ _).injective <| by
      rw [CommHopfAlgCat.specPointsHomEquiv_representedQuotientProjection,
        Comodule.specPointsHomEquiv_toProjectiveOrbit,
        fppfHomogeneousQuotientProjection_comp_standardWeightComplZeroIsoProjectiveOrbitPoints_hom]
  rw [Comodule.projectiveOrbitQuotientProjection_def, h]
  rfl

variable {M : Type u} [AddCommGroup M] [Module k M]
  [Comodule k (coordinateHopfAlgebra k (n + 2)) M] [Module.Finite k M]

/-- **Quotients of `GL_(n+2)` by overgroups of `P_({0}ᶜ)` are proper.** Over an algebraically
closed field, let the closed subgroup `H` cut out by `I` contain the maximal standard parabolic
omitting the first simple reflection. Given an isomorphism `e` from the fppf quotient `GL_(n+2)/H`
to the points of a projective orbit scheme, that orbit scheme is proper over `k`. -/
theorem
    isProper_projectiveOrbitToSpec_of_le_weightParabolicDefiningHopfIdeal_standardWeight_compl_zero
    {I : HopfIdeal k (coordinateHopfAlgebra k (n + 2))}
    (hI : I ≤ weightParabolicDefiningHopfIdeal k (standardWeight ({0}ᶜ : Finset (Fin (n + 1)))))
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra k (n + 2)) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := coordinateHopfAlgebra k (n + 2)) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := coordinateHopfAlgebra k (n + 2)) m hm) := by
  have := isProper_projectiveOrbitToSpec (k := k) (Pi.single 0 1 : Fin (n + 2) → k)
    (IsUnit.isUnimodular_pi (i := 0) isUnit_one)
  exact Comodule.isProper_projectiveOrbitToSpec_of_le hI
    (standardWeightComplZeroIsoProjectiveOrbitPoints k n) e

end TauCeti.GeneralLinear
