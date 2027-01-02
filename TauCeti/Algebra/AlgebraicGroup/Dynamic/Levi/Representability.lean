/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Representability of dynamic Levi subgroups

For a cocharacter `λ` of an affine group scheme, its dynamic Levi `Z(λ)` is represented by
the quotient by the sum of the defining Hopf ideals of `P(λ)` and `P(−λ)`. Thus it is the
scheme-theoretic intersection of the two opposite dynamic parabolics. The natural representing
isomorphism identifies quotient points with their ambient points, over every commutative value
algebra, including nonreduced ones. Restriction to the Levi identifies each function with
the constant coefficient of its conjugation family
(`BialgHom.mkQuotient_leviDefiningHopfIdeal_conjugationCoeff_zero_apply`).
A cocharacter factors through its own dynamic Levi (`BialgHom.leviDefiningHopfIdeal_le_ker`). If one
value `μ(ϖ)` of a cocharacter `μ` lies in `Z(λ)` and the base is separated for the powers of `ϖ`,
then `μ` factors through `Z(λ)`
(`TauCeti.Cocharacter.leviDefiningHopfIdeal_le_ker_of_pointsHom_mem_levi`).

No field, smoothness, reductivity, or finite-type hypothesis is needed. When the ambient
coordinate algebra is of finite type, its Levi quotient is of finite type by the existing
Hopf-ideal quotient API. This supplies the affine subgroup needed for the scheme-theoretic
Levi decomposition; it makes no claim that a dynamic parabolic has proper homogeneous quotient.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.

The representing isomorphism uses the same quotient-points construction as
`TauCeti.Cocharacter.parabolicPointsIso`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Cocharacter

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- The Hopf ideal cutting out the dynamic Levi, the scheme-theoretic intersection of the
parabolics of a cocharacter and its opposite. -/
noncomputable def leviDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    HopfIdeal R H :=
  parabolicDefiningHopfIdeal l ⊔ parabolicDefiningHopfIdeal l.oppositeCocharacter

/-- The Levi defining ideal is the sum of the two opposite parabolic defining ideals. -/
theorem leviDefiningHopfIdeal_def (l : H →ₐc[R] LaurentPolynomial R) :
    leviDefiningHopfIdeal l =
      parabolicDefiningHopfIdeal l ⊔ parabolicDefiningHopfIdeal l.oppositeCocharacter := (rfl)

/-- The Levi defining ideal contains the parabolic defining ideal: the dynamic Levi is a closed
subgroup of the dynamic parabolic. -/
theorem parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R) :
    parabolicDefiningHopfIdeal l ≤ leviDefiningHopfIdeal l :=
  le_sup_left.trans_eq (leviDefiningHopfIdeal_def l).symm

/-- Opposite cocharacters define the same closed Levi subgroup scheme. -/
@[simp]
theorem leviDefiningHopfIdeal_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    leviDefiningHopfIdeal l.oppositeCocharacter = leviDefiningHopfIdeal l := by
  simp only [leviDefiningHopfIdeal_def, BialgHom.oppositeCocharacter_oppositeCocharacter,
    sup_comm]

/-- In a commutative group the dynamic Levi subgroup of every cocharacter is the whole group. -/
@[simp]
theorem _root_.BialgHom.leviDefiningHopfIdeal_eq_bot [Coalgebra.IsCocomm R H]
    (l : H →ₐc[R] LaurentPolynomial R) : leviDefiningHopfIdeal l = ⊥ := by
  rw [leviDefiningHopfIdeal_def, l.parabolicDefiningHopfIdeal_eq_bot,
    l.oppositeCocharacter.parabolicDefiningHopfIdeal_eq_bot, sup_idem]

/-- The subgroup cut out by the Levi ideal is exactly the dynamic Levi, over every value
algebra. -/
@[simp]
theorem quotientPointsSubgroup_leviDefiningHopfIdeal (l : H →ₐc[R] LaurentPolynomial R)
    (A : CommAlgCat.{w} R) :
    CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (leviDefiningHopfIdeal l) A = levi A l := by
  rw [leviDefiningHopfIdeal_def, CommHopfAlgCat.quotientPointsSubgroup_sup,
    quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    quotientPointsSubgroup_parabolicDefiningHopfIdeal, parabolic_inf_oppositeCocharacter]

/-- A point lies in the dynamic Levi if and only if its kernel contains the defining ideal. -/
theorem _root_.BialgHom.mem_levi_iff_toIdeal_le_ker {A : Type w} [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] A)) :
    g ∈ levi A l ↔ (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker g.ofConv.toRingHom := by
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R A)]
  exact CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ _

/-- A cocharacter factors through its own dynamic Levi, so it kills every function vanishing
there. -/
theorem _root_.BialgHom.leviDefiningHopfIdeal_le_ker (l : H →ₐc[R] LaurentPolynomial R) :
    (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom := by
  have h : genericPoint R l ∈ levi (LaurentPolynomial R) l := genericPoint_mem_levi l
  rwa [BialgHom.mem_levi_iff_toIdeal_le_ker, l.genericPoint_self, ofConv_toConv] at h

/-- If one cocharacter factors through the Levi of another, the converse holds too. -/
theorem leviDefiningHopfIdeal_le_ker_symm {l m : H →ₐc[R] LaurentPolynomial R}
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    (leviDefiningHopfIdeal m).toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom := by
  have hm₀ : genericPoint R m ∈ levi (LaurentPolynomial R) l := by
    rwa [BialgHom.mem_levi_iff_toIdeal_le_ker, m.genericPoint_self, ofConv_toConv]
  have hm := levi_le_comap
    (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R (LaurentPolynomial R))) hm₀
  rw [Subgroup.mem_comap, mapValue_genericPoint] at hm
  apply (m.mem_levi_iff_toIdeal_le_ker (toConv l.toAlgHom)).mp
  rw [← l.genericPoint_self, mem_levi_iff, conjugate_apply, mul_inv_eq_iff_eq_mul]
  have hc : constPoint (LaurentPolynomial R) (genericPoint R l) =
      AlgHom.mapValue (IsScalarTower.toAlgHom R (LaurentPolynomial R)
        (LaurentPolynomial (LaurentPolynomial R))) (genericPoint R l) := by
    rw [constPoint_apply, AlgHom.mapValue_apply]
  rw [hc, genericPoint_eq_pointsHom l, mapValue_pointsHom]
  exact (l.commute_pointsHom_of_mem_levi hm _).eq

/-- **A cocharacter is contained in `Z(l)` if one value is.** Let `R` be separated for the powers of
`ϖ`, and let `ϖ` be invertible in an extension `K` of `R`. If `m(ϖ)` lies in `Z(l)(K)`, then `m`
factors through `Z(l)`. -/
theorem leviDefiningHopfIdeal_le_ker_of_pointsHom_mem_levi {R K H : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [FaithfulSMul R K] [CommRing H] [HopfAlgebra R H]
    {l m : H →ₐc[R] LaurentPolynomial R} {ϖ : R} [IsHausdorff (Ideal.span {ϖ}) R] {u : Kˣ}
    (hu : algebraMap R K ϖ = u) (hm : pointsHom K m u ∈ levi K l) :
    (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom := fun h hh ↦ by
  refine LaurentPolynomial.eq_zero_of_forall_laurentEval_pow_eq_zero
    (fun _ ↦ IsHausdorff.eq_zero_of_forall_pow_dvd ϖ) hu fun n ↦ ?_
  have hn : pointsHom K m (u ^ n) ∈ levi K l := by
    rw [map_pow]
    exact pow_mem hm n
  simpa [pointsHom_apply, BialgHom.mapDomain_apply, RingHom.mem_ker] using
    (l.mem_levi_iff_toIdeal_le_ker _).mp hn hh

/-- The universal point of the closed subgroup defined by the Levi ideal lies in the dynamic
Levi. -/
theorem toConv_mkQuotient_mem_levi (l : H →ₐc[R] LaurentPolynomial R) :
    toConv (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toAlgHom ∈
      levi (CommHopfAlgCat.quotient (.of R H) (leviDefiningHopfIdeal l)) l := by
  rw [l.mem_levi_iff_toIdeal_le_ker, ofConv_toConv, CommHopfAlgCat.mkQuotient_ker]

/-- Restriction to the dynamic Levi sends the constant Laurent coefficient of a function's
conjugation family to the restriction of the function itself. -/
-- Simplify before the quotient morphism and the coefficient reduce separately.
@[simp↓]
theorem _root_.BialgHom.mkQuotient_leviDefiningHopfIdeal_conjugationCoeff_zero_apply
    (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom
        (conjugationCoeff l 0 h) =
      (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom h := by
  -- Evaluate the limit at the universal Levi point.
  have hc := congrArg (fun p ↦ p.ofConv h) (limit_of_mem_levi (toConv_mkQuotient_mem_levi l))
  rw [limit_apply_eq_coeff_conjugate, coeff_conjugate] at hc
  simpa only [conjugationCoeff_apply, ofConv_toConv, BialgHom.coe_toAlgHom] using hc

/-- The same restriction formula for quotient classes, in the normal form of
`CommHopfAlgCat.mkQuotient_apply` and `conjugationCoeff_apply`. -/
@[simp]
theorem _root_.BialgHom.mk_leviDefiningHopfIdeal_coeff_zero_conjugationAlgHom
    (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    Ideal.Quotient.mk (leviDefiningHopfIdeal l).toIdeal ((conjugationAlgHom l h).coeff 0) =
      Ideal.Quotient.mk (leviDefiningHopfIdeal l).toIdeal h := by
  have e := l.mkQuotient_leviDefiningHopfIdeal_conjugationCoeff_zero_apply h
  rw [CommHopfAlgCat.mkQuotient_apply, CommHopfAlgCat.mkQuotient_apply, conjugationCoeff_apply] at e
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using e

/-- As linear maps, restriction to the Levi absorbs the degree-zero conjugation coefficient. -/
theorem _root_.BialgHom.mkQuotient_leviDefiningHopfIdeal_comp_conjugationCoeff_zero
    (l : H →ₐc[R] LaurentPolynomial R) :
    let q := (CommHopfAlgCat.mkQuotient (.of R H) (leviDefiningHopfIdeal l)).hom.toCoalgHom
    q.toLinearMap ∘ₗ conjugationCoeff l 0 = q.toLinearMap := by
  apply LinearMap.ext
  intro h
  simpa only [LinearMap.comp_apply, CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom] using
    l.mkQuotient_leviDefiningHopfIdeal_conjugationCoeff_zero_apply h

/-- The quotient by the Levi defining Hopf ideal represents the dynamic Levi functor. -/
noncomputable def leviPointsIso (l : H →ₐc[R] LaurentPolynomial R) :
    HopfAlgebra.pointsFunctor (R := R)
        (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (leviDefiningHopfIdeal l)) ≅ leviFunctor.{u, v, w} l :=
  CommHopfAlgCat.quotientPointsSubgroupRepresentingIso (_root_.CommHopfAlgCat.of R H)
    (leviDefiningHopfIdeal l) (fun A ↦ levi A l)
    (fun A _ ↦ by rw [quotientPointsSubgroup_leviDefiningHopfIdeal])

/-- The representing isomorphism sends a quotient point to its ambient point. -/
@[simp]
theorem coe_leviPointsIso_hom_app_apply (l : H →ₐc[R] LaurentPolynomial R)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R)
      (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
        (leviDefiningHopfIdeal l)) A) :
    ((ConcreteCategory.hom
      (X := HopfAlgebra.pointsFunctor (R := R)
        (H := CommHopfAlgCat.quotient (_root_.CommHopfAlgCat.of R H)
          (leviDefiningHopfIdeal l)) |>.obj A)
      (Y := GrpCat.of (levi A l))
      ((leviPointsIso l).hom.app A) f : levi A l) : WithConv (H →ₐ[R] A)) =
      CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (leviDefiningHopfIdeal l) A f := by
  unfold leviPointsIso
  exact CommHopfAlgCat.coe_quotientPointsSubgroupRepresentingIso_hom_app_apply
    (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l) _ _ A f

/-- Factoring a Levi point through the representing quotient recovers its ambient point. -/
@[simp]
theorem quotientPointsHom_leviPointsIso_inv_app_apply
    (l : H →ₐc[R] LaurentPolynomial R) (A : CommAlgCat.{w} R) (g : levi A l) :
    CommHopfAlgCat.quotientPointsHom (_root_.CommHopfAlgCat.of R H)
        (leviDefiningHopfIdeal l) A ((leviPointsIso l).inv.app A g) = g.val := by
  unfold leviPointsIso
  exact CommHopfAlgCat.quotientPointsHom_quotientPointsSubgroupRepresentingIso_inv_app_apply
    (_root_.CommHopfAlgCat.of R H) (leviDefiningHopfIdeal l) (fun A ↦ levi A l) _ A g

end TauCeti.Cocharacter
