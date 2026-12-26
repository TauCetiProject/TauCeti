/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.XPow.SubC
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XSqAddOne

/-!
# Weil divisors on the projective line

The closed points of the projective line `ℙ¹_k` over a field `k` are the places of the rational
function field `k(X)` (`TauCeti.AlgebraicGeometry.projectiveLine.equivPlace`). Reindexing along
this bijection identifies the Weil divisors of `ℙ¹_k` with the divisors of `k(X)`
(`TauCeti.AlgebraicGeometry.projectiveLine.equivDivisor`). The identification preserves the degree,
the residue-degree-weighted degree on `ℙ¹_k` going to the place-degree-weighted degree on `k(X)`,
and principal divisors, the divisor of a rational function on `ℙ¹_k` going to the divisor of the
corresponding element of `k(X)` under `TauCeti.AlgebraicGeometry.projectiveLine.functionFieldEquiv`.

Two computations on `ℙ¹_k` follow. The prime divisor of the closed point of an irreducible
polynomial `p` has degree `deg p`, the degree of the place of `p`; over `ℚ`, the closed point of
`X² + 1` has degree `2` although its prime divisor has a single coefficient `1`. The divisor of the
affine coordinate `X₁ / X₀` is `[0] - [∞]`, the scheme-theoretic form of `div x = P_X - P_∞` on
`k(X)` (`TauCeti.Divisor.principal_X`).

## Main declarations

All in the namespace `TauCeti.AlgebraicGeometry.projectiveLine`:

* `equivDivisor`: the additive equivalence between Weil divisors of `ℙ¹_k` and divisors of `k(X)`,
  compatible with coefficients, prime divisors and effectivity.
* `ord_equivPlace`: orders at a closed point are orders at its place.
* `degree_equivDivisor`, `relativeDegree_equivDivisor_symm`: compatibility with degrees.
* `equivDivisor_principal`, `equivDivisor_symm_principal`: compatibility with principal divisors.
* `linearlyEquivalent_equivDivisor_iff`: compatibility with linear equivalence.
* `relativeDegree_ofPoint_equivPlace_symm_adicOfIrreducible`: the prime divisor of the closed
  point of an irreducible `p` has degree `deg p`.
* `relativeDegree_ofPoint_X_sq_add_one`: on `ℙ¹_ℚ`, the closed point of `X² + 1` has degree `2`.
* `principalDivisor_coordinateFunction`: the divisor of the affine coordinate is `[0] - [∞]`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 1.2 and Appendix B.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (k : Type u) [Field k]

/-- **Orders at a closed point of `ℙ¹_k` are orders at its place**: the order at
`equivPlace k x` of the image in `k(X)` of a rational function `f` on `ℙ¹_k` is the order of
vanishing of `f` at `x`. -/
@[simp]
theorem ord_equivPlace (x : CodimensionOnePoint (projectiveLine k))
    (f : (projectiveLine k).functionField) :
    (equivPlace k x).ord (functionFieldEquiv k f) = (projectiveLine k).ord f x := by
  rw [equivPlace_apply, Place.ord_map, AlgEquiv.symm_apply_apply,
    CodimensionOnePoint.toPlace_ord]

/-- **Weil divisors on `ℙ¹_k` are divisors of `k(X)`**: reindexing along `equivPlace` identifies
`SchemeWeilDivisor (projectiveLine k)` with `Divisor k (RatFunc k)`. -/
noncomputable def equivDivisor : SchemeWeilDivisor (projectiveLine k) ≃+ Divisor k (RatFunc k) :=
  Finsupp.domCongr (equivPlace k)

/-- `equivDivisor` is reindexing along `equivPlace`. -/
theorem equivDivisor_eq_domCongr : equivDivisor k = Finsupp.domCongr (equivPlace k) :=
  (rfl)

/-- `equivDivisor` factors through divisors of the scheme's function field, followed by transport
along `functionFieldEquiv`. -/
theorem equivDivisor_eq_trans :
    equivDivisor k =
      (SchemeWeilDivisor.equivFunctionFieldDivisor
        (Scheme.IsCurveOver.valuativeCriterion_existence (k := k) (X := projectiveLine k))
        (Scheme.IsCurveOver.coheight_le_one (k := k))).trans
        (Finsupp.domCongr (Place.mapEquiv (functionFieldEquiv k))) := by
  have heq : equivPlace k =
      (CodimensionOnePoint.equivPlace
        (Scheme.IsCurveOver.valuativeCriterion_existence (k := k) (X := projectiveLine k))
        (Scheme.IsCurveOver.coheight_le_one (k := k))).trans
        (Place.mapEquiv (functionFieldEquiv k)) :=
    Equiv.ext fun p ↦ by
      rw [equivPlace_apply, Equiv.trans_apply, CodimensionOnePoint.equivPlace_apply,
        Place.mapEquiv_apply]
  rw [equivDivisor_eq_domCongr, heq, ← Finsupp.domCongr_trans,
    ← SchemeWeilDivisor.equivFunctionFieldDivisor_eq_domCongr]

/-- The coefficient of `equivDivisor k D` at a place `P` is the coefficient of `D` at the closed
point of `P`. -/
@[simp]
theorem coeff_equivDivisor (D : SchemeWeilDivisor (projectiveLine k)) (P : Place k (RatFunc k)) :
    WeilDivisor.coeff (equivDivisor k D) P = WeilDivisor.coeff D ((equivPlace k).symm P) := by
  rw [equivDivisor_eq_domCongr, WeilDivisor.coeff_domCongr]

/-- Pulling a divisor of `k(X)` back to `ℙ¹_k` reads its coefficient at `x` at the place
`equivPlace k x`. -/
@[simp]
theorem coeff_equivDivisor_symm (D : Divisor k (RatFunc k))
    (x : CodimensionOnePoint (projectiveLine k)) :
    WeilDivisor.coeff ((equivDivisor k).symm D) x = WeilDivisor.coeff D (equivPlace k x) := by
  rw [equivDivisor_eq_domCongr, Finsupp.domCongr_symm, WeilDivisor.coeff_domCongr,
    Equiv.symm_symm]

/-- `equivDivisor` sends the prime divisor of a closed point to the prime divisor of its place. -/
@[simp]
theorem equivDivisor_ofPoint (x : CodimensionOnePoint (projectiveLine k)) :
    equivDivisor k (WeilDivisor.ofPoint x) = WeilDivisor.ofPoint (equivPlace k x) :=
  WeilDivisor.domCongr_ofPoint (equivPlace k) x

/-- Pulling back a prime divisor of `k(X)` gives the prime divisor at the closed point of the
place. -/
@[simp]
theorem equivDivisor_symm_ofPoint (P : Place k (RatFunc k)) :
    (equivDivisor k).symm (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint ((equivPlace k).symm P) := by
  rw [AddEquiv.symm_apply_eq, equivDivisor_ofPoint, Equiv.apply_symm_apply]

/-- `equivDivisor` preserves coefficientwise inequalities. -/
@[simp]
theorem equivDivisor_le_iff {D E : SchemeWeilDivisor (projectiveLine k)} :
    equivDivisor k D ≤ equivDivisor k E ↔ D ≤ E := by
  simpa only [equivDivisor_eq_domCongr, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain] using
    Finsupp.mapDomain_le_mapDomain_iff_le (equivPlace k).injective D E

/-- `(equivDivisor k).symm` preserves coefficientwise inequalities. -/
@[simp]
theorem equivDivisor_symm_le_iff {D E : Divisor k (RatFunc k)} :
    (equivDivisor k).symm D ≤ (equivDivisor k).symm E ↔ D ≤ E := by
  rw [← equivDivisor_le_iff, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- `equivDivisor` preserves effective divisors. -/
@[simp]
theorem equivDivisor_nonneg_iff {D : SchemeWeilDivisor (projectiveLine k)} :
    0 ≤ equivDivisor k D ↔ 0 ≤ D := by
  rw [← map_zero (equivDivisor k), equivDivisor_le_iff]

/-- `(equivDivisor k).symm` preserves effective divisors. -/
@[simp]
theorem equivDivisor_symm_nonneg_iff {D : Divisor k (RatFunc k)} :
    0 ≤ (equivDivisor k).symm D ↔ 0 ≤ D := by
  rw [← equivDivisor_nonneg_iff, AddEquiv.apply_symm_apply]

/-- **Degree comparison on `ℙ¹_k`**: the degree of `equivDivisor k D`, weighting each place by its
degree, is the degree of `D`, weighting each closed point by its residue degree over `k`. -/
@[simp]
theorem degree_equivDivisor (D : SchemeWeilDivisor (projectiveLine k)) :
    Divisor.degree (equivDivisor k D) =
      SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) D := by
  rw [equivDivisor, Divisor.degree_apply, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain,
    SchemeWeilDivisor.relativeDegree_apply]
  simp only [degree_equivPlace]

/-- The scheme-theoretic degree of `(equivDivisor k).symm D` is the degree of `D`. -/
@[simp]
theorem relativeDegree_equivDivisor_symm (D : Divisor k (RatFunc k)) :
    SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) ((equivDivisor k).symm D) =
      Divisor.degree D := by
  rw [← degree_equivDivisor, AddEquiv.apply_symm_apply]

/-- **Principal divisors on `ℙ¹_k` are principal divisors of `k(X)`**: the divisor of a rational
function `z` on `ℙ¹_k` goes to the divisor of its image under `functionFieldEquiv`. -/
@[simp]
theorem equivDivisor_principal (z : (projectiveLine k).functionFieldˣ) :
    equivDivisor k ((WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).principalDivisor
        (Additive.ofMul z)) =
      Divisor.principal (IsFunctionField.ratFunc k) (Units.map (functionFieldEquiv k) z) := by
  rw [equivDivisor_eq_trans, AddEquiv.trans_apply,
    SchemeWeilDivisor.equivFunctionFieldDivisor_principal _ _
      (Scheme.IsCurveOver.isFunctionField (k := k)),
    Place.mapEquiv_eq_equivOfRingEquiv,
    Divisor.domCongr_equivOfRingEquiv_principal _ _ _ _ (IsFunctionField.ratFunc k)]
  exact congrArg _ (Units.ext (by simp))

/-- Pulling back the principal divisor of `z ∈ k(X)ˣ` gives the principal divisor on `ℙ¹_k` of
its preimage under `functionFieldEquiv`. -/
@[simp]
theorem equivDivisor_symm_principal (z : (RatFunc k)ˣ) :
    (equivDivisor k).symm (Divisor.principal (IsFunctionField.ratFunc k) z) =
      (WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).principalDivisor
        (Additive.ofMul (Units.map (functionFieldEquiv k).symm z)) := by
  rw [AddEquiv.symm_apply_eq, equivDivisor_principal]
  exact congrArg _ (Units.ext (by simp))

/-- **Linear equivalence on `ℙ¹_k` is linear equivalence in `k(X)`.** -/
@[simp]
theorem linearlyEquivalent_equivDivisor_iff {D E : SchemeWeilDivisor (projectiveLine k)} :
    (Place.orderSystem (IsFunctionField.ratFunc k)).LinearlyEquivalent (equivDivisor k D)
        (equivDivisor k E) ↔
      (WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).LinearlyEquivalent D E := by
  rw [← SchemeWeilDivisor.linearlyEquivalent_equivFunctionFieldDivisor_iff
      (Scheme.IsCurveOver.valuativeCriterion_existence (k := k) (X := projectiveLine k))
      (Scheme.IsCurveOver.coheight_le_one (k := k)) (Scheme.IsCurveOver.isFunctionField (k := k)),
    ← WeilDivisor.OrderSystem.divisorClass_eq_iff, ← WeilDivisor.OrderSystem.divisorClass_eq_iff,
    ← (Divisor.classGroupEquivOfRingEquiv (RingEquiv.refl k) (functionFieldEquiv k).toRingEquiv
      (id (functionFieldEquiv k).commutes) (Scheme.IsCurveOver.isFunctionField (k := k))
      (IsFunctionField.ratFunc k)).injective.eq_iff,
    Divisor.classGroupEquivOfRingEquiv_divisorClass,
    Divisor.classGroupEquivOfRingEquiv_divisorClass]
  simp only [equivDivisor_eq_trans, AddEquiv.trans_apply, Place.mapEquiv_eq_equivOfRingEquiv]

/-- Pulling back divisors along `equivDivisor` preserves and reflects linear equivalence. -/
@[simp]
theorem linearlyEquivalent_equivDivisor_symm_iff {D E : Divisor k (RatFunc k)} :
    (WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).LinearlyEquivalent
        ((equivDivisor k).symm D) ((equivDivisor k).symm E) ↔
      (Place.orderSystem (IsFunctionField.ratFunc k)).LinearlyEquivalent D E := by
  rw [← linearlyEquivalent_equivDivisor_iff, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The prime divisor of the closed point of a place `P` of `k(X)` has the degree of `P`. -/
theorem relativeDegree_ofPoint_equivPlace_symm (P : Place k (RatFunc k)) :
    SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
        (WeilDivisor.ofPoint ((equivPlace k).symm P)) = P.degree := by
  rw [← degree_equivDivisor, equivDivisor_ofPoint, Equiv.apply_symm_apply, Divisor.degree_ofPoint]

/-- **The closed point of an irreducible polynomial**: on `ℙ¹_k`, the prime divisor of the closed
point of an irreducible `p ∈ k[X]` has degree `deg p`, the degree of the place of `p`. -/
theorem relativeDegree_ofPoint_equivPlace_symm_adicOfIrreducible {p : k[X]} (hp : Irreducible p) :
    SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
        (WeilDivisor.ofPoint ((equivPlace k).symm (Place.adicOfIrreducible hp))) = p.natDegree := by
  rw [relativeDegree_ofPoint_equivPlace_symm, Place.degree_adicOfIrreducible]

/-- **The closed point `X² + 1` of `ℙ¹_ℚ` has degree two**, the degree of the place of `X² + 1` of
`ℚ(X)` (`TauCeti.Place.degree_adicOfIrreducible_X_sq_add_one`), whose residue field is `ℚ(i)`. The
prime divisor of the point has the single coefficient `1`, so an unweighted count of coefficients
would give `1`. -/
theorem relativeDegree_ofPoint_X_sq_add_one :
    SchemeWeilDivisor.relativeDegree (projectiveLine ℚ ↘ Spec (.of ℚ))
        (WeilDivisor.ofPoint ((equivPlace ℚ).symm
          (Place.adicOfIrreducible (irreducible_X_sq_add_one ℚ)))) = 2 := by
  rw [relativeDegree_ofPoint_equivPlace_symm, Place.degree_adicOfIrreducible_X_sq_add_one,
    Nat.cast_ofNat]

/-- **The divisor of the affine coordinate of `ℙ¹_k` is `[0] - [∞]`**: the rational function
`X₁ / X₀` has a simple zero at the closed point of the place of `X`, a simple pole at the closed
point of the place at infinity, and no other zeros or poles. Under `equivDivisor` this is
`div x = P_X - P_∞` on `k(X)` (`TauCeti.Divisor.principal_X`). -/
theorem principalDivisor_coordinateFunction :
    (WeilDivisor.OrderSystem.ofScheme (projectiveLine k)).principalDivisor
        (Additive.ofMul (Units.mk0 (coordinateFunction k) (coordinateFunction_ne_zero k))) =
      WeilDivisor.ofPoint ((equivPlace k).symm (Place.adicOfIrreducible (irreducible_X (R := k)))) -
        WeilDivisor.ofPoint ((equivPlace k).symm (Place.infty k)) := by
  apply (equivDivisor k).injective
  rw [equivDivisor_principal, map_sub, equivDivisor_ofPoint, equivDivisor_ofPoint,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Divisor.principal_X]
  exact congrArg _ (Units.ext (functionFieldEquiv_coordinateFunction k))

end TauCeti.AlgebraicGeometry.projectiveLine
