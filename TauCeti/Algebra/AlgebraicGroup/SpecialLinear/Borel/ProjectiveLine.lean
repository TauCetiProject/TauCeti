/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Transitive
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.ProjectiveLine.Basic
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Borel

/-!
# The flag variety of `SL₂` is the projective line

Let `B` be the upper-triangular closed subgroup scheme of `SL₂` over a field `k`, cut out by
`SpecialLinear.Borel.definingHopfIdeal k`. In the standard representation `k²`, the subgroup `B`
is the scheme-theoretic stabilizer of the line `k e₀` spanned by the first standard basis vector,
and the rational points of `SL₂` carry this line onto every line of `k²`: a nonzero vector `v`
is the first column of a determinant-one matrix.

Over an algebraically closed field the projective orbit scheme of `[e₀]` therefore represents the
homogeneous quotient `SL₂/B` and is the whole projective line `ℙ¹ = P(k²)`
(`SpecialLinear.Borel.isIso_projectiveOrbitι_single`), so `SL₂/B` is isomorphic, as an fppf sheaf,
to the sheaf of points of `ℙ¹` (`SpecialLinear.Borel.fppfHomogeneousQuotientIsoProjectiveLine`).
In particular `SL₂/B` is proper over `k`.
Since `B` is a Borel subgroup, the characterization of parabolic subgroups by properness then
holds for `SL₂` without further input: a closed subgroup `H` of `SL₂` has proper homogeneous
quotient `SL₂/H` exactly when `H` contains a Borel subgroup
(`SpecialLinear.Borel.isProper_projectiveOrbitToSpec_iff_exists_le`), and a smooth `H` has proper
homogeneous quotient exactly when it is parabolic
(`SpecialLinear.Borel.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed`). In
characteristic zero the smoothness hypothesis is not needed.

## Main declarations

All declarations below are in the `TauCeti.SpecialLinear.Borel` namespace.

* `stabilizerHopfIdeal_span_single_eq_definingHopfIdeal`: `B` is the stabilizer of the line
  `k e₀`.
* `exists_span_basePointsRepresentation_single_eq`: the rational points of `SL₂` act
  transitively on the lines of `k²`.
* `fppfHomogeneousQuotientIsoProjectiveOrbitPoints`: `SL₂/B` is represented by the orbit scheme of
  `[e₀]`.
* `isIso_projectiveOrbitι_single`: that orbit scheme is the whole projective line.
* `fppfHomogeneousQuotientIsoProjectiveLine`: `SL₂/B` is the projective line `ℙ(k²)`, with
  `fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveLine_hom`
  describing it on cosets.
* `isProper_projectiveOrbitToSpec_of_le_definingHopfIdeal`: `SL₂/H` is proper for every closed
  subgroup `H` containing `B`.
* `isProper_projectiveOrbitToSpec_iff_exists_le`: `SL₂/H` is proper exactly when `H` contains a
  Borel subgroup.
* `isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed`: a smooth closed subgroup `H` of
  `SL₂` has proper homogeneous quotient exactly when it is parabolic.
* `isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero`: the same for every
  closed subgroup in characteristic zero.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16 and Example 17.19.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry Module
open scoped Matrix

namespace TauCeti.SpecialLinear.Borel

universe u

attribute [local instance] SpecialLinear.standardComodule

section Field

variable (k : Type u) [Field k]

/-- **The standard Borel subgroup of `SL₂` is the stabilizer of a line.** The upper-triangular
subgroup `B` of `SL₂` is the scheme-theoretic stabilizer of the line `k e₀` of the standard
representation `k²`. -/
theorem stabilizerHopfIdeal_span_single_eq_definingHopfIdeal :
    (k ∙ (Pi.single 0 1 : Fin 2 → k)).stabilizerHopfIdeal
        (SpecialLinear.coordinateHopfAlgebra k 2) = definingHopfIdeal k := by
  have hspan : (k ∙ (Pi.single 0 1 : Fin 2 → k)) =
      Submodule.span k (Pi.basisFun k (Fin 2) '' {0}) := by
    rw [Set.image_singleton, Pi.basisFun_apply]
  -- The only coefficient joining the complement of `{0}` to `{0}` is the lower-left coordinate.
  have hcoeff : Comodule.coefficientMatrix (C := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.basisFun k (Fin 2)) 1 0 = lowerLeftCoordinate k := by
    rw [SpecialLinear.coefficientMatrix_basisFun, Matrix.map_apply,
      GeneralLinear.genericMatrix_apply, lowerLeftCoordinate_def,
      GeneralLinear.Borel.lowerLeftCoordinate_def]
  have hiff := (Pi.basisFun k (Fin 2)).stabilizerHopfIdeal_span_image_le_iff
    (H := SpecialLinear.coordinateHopfAlgebra k 2) {0}
  apply le_antisymm
  · rw [hspan, hiff]
    intro i hi j hj
    obtain rfl : i = 1 := by fin_cases i <;> simp_all
    obtain rfl : j = 0 := hj
    rw [hcoeff, ← HopfIdeal.mem_toIdeal, definingHopfIdeal_toIdeal]
    exact Ideal.mem_span_singleton_self _
  · rw [← HopfIdeal.toIdeal_le_toIdeal, definingHopfIdeal_toIdeal, Ideal.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe, HopfIdeal.mem_toIdeal, ← hcoeff, hspan]
    exact (hiff _).mp le_rfl 1 (by simp) 0 rfl

/-- **`SL₂` acts transitively on the lines of `k²`.** Every nonzero vector `v` spans the image of
the line `k e₀` under some rational point of `SL₂`: indeed `v` is the first column of a
determinant-one matrix. -/
theorem exists_span_basePointsRepresentation_single_eq (v : Fin 2 → k) (hv : v ≠ 0) :
    ∃ g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k),
      k ∙ Comodule.basePointsRepresentation (Fin 2 → k) g (Pi.single 0 1) = k ∙ v := by
  obtain ⟨M, hM⟩ := SpecialLinear.exists_specialLinearGroup_mulVec k 2 le_rfl hv
    (Pi.single_ne_zero_iff.mpr one_ne_zero)
  refine ⟨(SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm M, ?_⟩
  rw [SpecialLinear.basePointsRepresentation_eq_mulVec, MulEquiv.apply_symm_apply, hM]

end Field

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k]

variable (k) in
/-- **`SL₂/B` is represented by the orbit of the line `k e₀`.** Over an algebraically closed
field, the fppf homogeneous quotient of `SL₂` by its upper-triangular subgroup is isomorphic to
the sheaf of points of the projective orbit scheme of `[e₀]` in `P(k²)`. -/
noncomputable def fppfHomogeneousQuotientIsoProjectiveOrbitPoints :
    CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0) :=
  eqToIso (by rw [stabilizerHopfIdeal_span_single_eq_definingHopfIdeal]) ≪≫
    Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints _
      (MultiplicativeGroup.isUnimodular_single k 0)

variable (k) in
/-- The representing isomorphism of `SL₂/B` restricts to the orbit map of `[e₀]` along the
projection `SL₂ ⟶ SL₂/B`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≫ (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := SpecialLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0) := by
  have key : ∀ {I J : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)} (h : I = J),
      CommHopfAlgCat.fppfHomogeneousQuotientProjection _ J ≫
          (eqToHom (congrArg (CommHopfAlgCat.fppfHomogeneousQuotient _) h.symm)).hom =
        CommHopfAlgCat.fppfHomogeneousQuotientProjection _ I := by
    rintro _ _ rfl
    simp
  simp only [fppfHomogeneousQuotientIsoProjectiveOrbitPoints, Iso.trans_hom, eqToIso.hom]
  rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc,
    key (stabilizerHopfIdeal_span_single_eq_definingHopfIdeal k),
    Comodule.fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoLineOrbitPoints_hom]

variable (k) in
/-- **The flag variety of `SL₂` is the projective line.** Over an algebraically closed field,
the projective orbit scheme of `[e₀]`, which represents `SL₂/B`, is all of `ℙ¹ = P(k²)`: its
inclusion into projective space is an isomorphism. -/
theorem isIso_projectiveOrbitι_single :
    IsIso (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0)) :=
  Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq _ _
    (exists_span_basePointsRepresentation_single_eq k)

variable (k) in
/-- The orbit scheme of `[e₀]`, which represents `SL₂/B`, is proper over `k`. -/
theorem isProper_projectiveOrbitToSpec_single :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0)) :=
  Comodule.isProper_projectiveOrbitToSpec_of_forall_exists_span_eq _ _
    (exists_span_basePointsRepresentation_single_eq k)

variable (k) in
/-- **`SL₂/B` is the projective line.** Over an algebraically closed field, the homogeneous
quotient of `SL₂` by its upper-triangular subgroup is isomorphic, as an fppf sheaf, to the sheaf
of points of the projective line `ℙ(k²) = Proj (Sym (k²)^∨)` of lines in `k²`. The isomorphism
sends the coset of a point `g` to the line through its first column `g e₀`. -/
noncomputable def fppfHomogeneousQuotientIsoProjectiveLine :
    CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≅
      CommAlgCat.pointsSheaf
        (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k)))) :=
  haveI := isIso_projectiveOrbitι_single k
  fppfHomogeneousQuotientIsoProjectiveOrbitPoints k ≪≫
    (CommAlgCat.pointsSheafFunctor k).mapIso
      (Over.isoMk (asIso (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0)))
        (Comodule.projectiveOrbitToSpec_def _ _).symm)

variable (k) in
/-- The isomorphism `SL₂/B ≅ ℙ(k²)` restricts along the projection `SL₂ ⟶ SL₂/B` to the orbit
map of `[e₀]` followed by the inclusion of its orbit scheme: an `A`-point `g` of `SL₂` goes to the
`A`-point `Spec A ⟶ SL₂ ⟶ ℙ(k²)` of the projective line given by the line through `g e₀`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveLine_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≫ (fppfHomogeneousQuotientIsoProjectiveLine k).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := SpecialLinear.coordinateHopfAlgebra k 2)
          (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0) ≫
        ((CommAlgCat.pointsSheafFunctor k).map
          (Over.homMk (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
            (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0))
            (Comodule.projectiveOrbitToSpec_def _ _).symm)).hom := by
  rw [fppfHomogeneousQuotientIsoProjectiveLine, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc,
    fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom,
    Functor.mapIso_hom]
  -- The forward morphism of `Over.isoMk e w` is `Over.homMk e.hom w` by construction.
  rfl

variable {M : Type u} [AddCommGroup M] [Module k M]
  [Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M] [Module.Finite k M]

/-- **Quotients of `SL₂` by overgroups of `B` are proper.** Over an algebraically closed field,
if the closed subgroup `H` cut out by `I` contains the upper-triangular subgroup, every projective
orbit scheme representing `SL₂/H` is proper over `k`. -/
theorem isProper_projectiveOrbitToSpec_of_le_definingHopfIdeal
    {I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2)} (hI : I ≤ definingHopfIdeal k)
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
      m hm) := by
  exact Comodule.isProper_projectiveOrbitToSpec_of_le_stabilizerHopfIdeal_of_forall_exists_span_eq
    _ (MultiplicativeGroup.isUnimodular_single k 0)
    (exists_span_basePointsRepresentation_single_eq k)
    (hI.trans (stabilizerHopfIdeal_span_single_eq_definingHopfIdeal k).ge) e

/-- **Proper is containing a Borel subgroup, for `SL₂`.** Over an algebraically closed field, a
projective orbit scheme representing `SL₂/H` is proper over the base field exactly when the
closed subgroup `H` cut out by `I` contains a Borel subgroup. No smoothness of `H` is needed. -/
theorem isProper_projectiveOrbitToSpec_iff_exists_le
    (I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2))
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
        m hm) ↔
      ∃ B : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2),
        HopfIdeal.IsBorelOverAlgClosed k
          (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) B ∧ I ≤ B := by
  have := isProper_projectiveOrbitToSpec_single k
  exact (SpecialLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k 2
    ).isProper_projectiveOrbitToSpec_iff_exists_le
    (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) I e

/-- **Proper is parabolic for `SL₂`.** Over an algebraically closed field, a smooth closed
subgroup `H` of `SL₂` has a proper homogeneous quotient `SL₂/H`, represented by a projective orbit
scheme, exactly when `H` is parabolic. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
    (I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2))
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I).obj)
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
        m hm) ↔
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I := by
  have := isProper_projectiveOrbitToSpec_single k
  exact (SpecialLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k 2
    ).isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
    (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k) I hI e

/-- **Proper is parabolic for `SL₂` in characteristic zero.** Over an algebraically closed field
of characteristic zero, a closed subgroup `H` of `SL₂` has a proper homogeneous quotient `SL₂/H`
exactly when it is parabolic. Cartier's theorem supplies the smoothness of `H`. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero [CharZero k]
    (I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2))
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
        m hm) ↔
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I :=
  isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed I
    (smoothCommHopfAlgProperty_of_charZero k _) e

end AlgClosed

end TauCeti.SpecialLinear.Borel
