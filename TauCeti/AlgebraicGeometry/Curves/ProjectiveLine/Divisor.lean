/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.XPow.SubC
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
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
  the instance of `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.equivDivisorOfAlgEquiv` along
  `functionFieldEquiv`, whose lemmas give its compatibility with coefficients, prime divisors,
  effectivity, degrees, principal divisors and linear equivalence.
* `equivDivisor_eq_domCongr`: `equivDivisor` is reindexing along `equivPlace`.
* `ord_equivPlace`: orders at a closed point are orders at its place.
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

/-- **Weil divisors on `ℙ¹_k` are divisors of `k(X)`**: the identification
`SchemeWeilDivisor (projectiveLine k) ≃+ Divisor k (RatFunc k)` of
`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.equivDivisorOfAlgEquiv` along `functionFieldEquiv`.
It is reducible, so the coefficient, prime-divisor, effectivity, degree, principal-divisor and
linear-equivalence lemmas of `SchemeWeilDivisor.equivDivisorOfAlgEquiv` apply to it directly.
Rewrite with `equivPlace_apply` in reverse, or simplify with `equivPlace_symm_apply`, to express
their results using `equivPlace`. -/
noncomputable abbrev equivDivisor : SchemeWeilDivisor (projectiveLine k) ≃+ Divisor k (RatFunc k) :=
  SchemeWeilDivisor.equivDivisorOfAlgEquiv
    (Scheme.IsCurveOver.valuativeCriterion_existence (k := k) (X := projectiveLine k))
    (Scheme.IsCurveOver.coheight_le_one (k := k)) (functionFieldEquiv k)

/-- `equivDivisor` is reindexing along `equivPlace`. -/
theorem equivDivisor_eq_domCongr : equivDivisor k = Finsupp.domCongr (equivPlace k) := by
  rw [equivDivisor, SchemeWeilDivisor.equivDivisorOfAlgEquiv_eq_domCongr]
  congr 1
  exact Equiv.ext fun x ↦ by
    rw [equivPlace_apply, Equiv.trans_apply, CodimensionOnePoint.equivPlace_apply,
      Place.mapEquiv_apply]

/-- The prime divisor of the closed point of a place `P` of `k(X)` has the degree of `P`. -/
theorem relativeDegree_ofPoint_equivPlace_symm (P : Place k (RatFunc k)) :
    SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
        (WeilDivisor.ofPoint ((equivPlace k).symm P)) = P.degree := by
  rw [← WeilDivisor.domCongr_ofPoint, ← Finsupp.domCongr_symm, ← equivDivisor_eq_domCongr,
    SchemeWeilDivisor.relativeDegree_equivDivisorOfAlgEquiv_symm, Divisor.degree_ofPoint]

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
  rw [SchemeWeilDivisor.equivDivisorOfAlgEquiv_principal _ _ (IsFunctionField.ratFunc k), map_sub,
    equivDivisor_eq_domCongr, WeilDivisor.domCongr_ofPoint, WeilDivisor.domCongr_ofPoint,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Divisor.principal_X]
  exact congrArg _ (Units.ext (functionFieldEquiv_coordinateFunction k))

end TauCeti.AlgebraicGeometry.projectiveLine
