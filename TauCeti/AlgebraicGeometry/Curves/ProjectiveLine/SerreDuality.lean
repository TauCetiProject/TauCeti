/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality

/-!
# Canonical divisors and Serre duality on the projective line

The projective line `ℙ¹_k` over a field `k` is a regular proper curve of genus zero:
`dim_k H¹(ℙ¹_k, 𝒪) = 0` (`TauCeti.AlgebraicGeometry.projectiveLine.genus_eq_zero`), and this is the
genus of its function field `k(ℙ¹_k) ≅ k(t)` defined through Riemann's theorem. The point at
infinity is rational, so `k` is integrally closed in `k(ℙ¹_k)`, and the Serre duality of divisor
sheaves applies
(`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.nonempty_cohomologyOneDualEquivCohomologyZero`).

In genus zero a canonical divisor has degree `2g - 2 = -2`, and conversely every divisor `K` of
degree `-2` is canonical, since the condition `dim_k H⁰(𝒪(K)) ≥ g = 0` on global sections is
empty. In particular `K = -2 · [x]` is canonical for every rational point `x`, such as the point
at infinity (`TauCeti.AlgebraicGeometry.projectiveLine.residueDegree_equivMonicIrreducible_none`).
This is the scheme form of `TauCeti.divisorClass_neg_two_zsmul_ofPoint_infty`, the canonical
class `-2 · P_∞` of `k(t)`, which is the divisor of the differential `dt`. Serre duality with
`K = -2 · [x]` gives `H¹(ℙ¹_k, 𝒪(-2 · [x]))^∨ ≃ H⁰(ℙ¹_k, 𝒪)`, so
`dim_k H¹(ℙ¹_k, 𝒪(-2 · [x])) = dim_k H⁰(ℙ¹_k, 𝒪) = 1`.

## Main results

All in the namespace `TauCeti.AlgebraicGeometry.projectiveLine`:

* `isIntegrallyClosedIn_functionField`: `k` is integrally closed in the function field of `ℙ¹_k`.
* `genus_functionField_eq_zero`: the function field of `ℙ¹_k` has genus zero.
* `divisorClass_equivFunctionFieldDivisor_eq_canonicalClass_iff`: a divisor on `ℙ¹_k` is
  canonical exactly when it has degree `-2`.
* `divisorClass_equivFunctionFieldDivisor_neg_two_zsmul_ofPoint`: `-2 · [x]` is canonical for
  every rational point `x`.
* `finrank_cohomology_one_sheaf_neg_two_zsmul_ofPoint_eq_one`:
  `dim_k H¹(ℙ¹_k, 𝒪(-2 · [x])) = 1` for every rational point `x`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.6.2 and Proposition 1.7.4.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example II.8.20.1 (the canonical
  sheaf of `ℙ¹` is `𝒪(-2)`) and Corollary III.7.7 (Serre duality).
-/

public section

open AlgebraicGeometry Order
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

/-- **The projective line has exact constants**: `k` is integrally closed in the function field of
`ℙ¹_k`, because the point at infinity has residue degree one. -/
theorem isIntegrallyClosedIn_functionField :
    IsIntegrallyClosedIn k (projectiveLine k).functionField :=
  (projectiveLine k).isIntegrallyClosedIn_functionField_of_residueDegree_eq_one
    (residueDegree_equivMonicIrreducible_none k)

/-- **The function field of the projective line has genus zero**: the genus of `k(ℙ¹_k)` defined
through Riemann's theorem is `dim_k H¹(ℙ¹_k, 𝒪) = 0`. -/
theorem genus_functionField_eq_zero : genus k (projectiveLine k).functionField = 0 := by
  rw [← SchemeWeilDivisor.genus_eq_genus_functionField
    (Scheme.IsCurveOver.valuativeCriterion_existence k _)
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.isFunctionField (X := projectiveLine k))
    (isIntegrallyClosedIn_functionField k)]
  exact genus_eq_zero k

/-- **The canonical divisors of the projective line are the divisors of degree `-2`.** A Weil
divisor `K` on `ℙ¹_k` is canonical, that is, its function-field divisor represents the canonical
class of `k(ℙ¹_k)`, exactly when `deg K = -2`. -/
theorem divisorClass_equivFunctionFieldDivisor_eq_canonicalClass_iff
    (K : SchemeWeilDivisor (projectiveLine k)) :
    (Place.orderSystem (Scheme.IsCurveOver.isFunctionField (X := projectiveLine k))).divisorClass
        (SchemeWeilDivisor.equivFunctionFieldDivisor
          (Scheme.IsCurveOver.valuativeCriterion_existence k _)
          (Scheme.IsCurveOver.coheight_le_one (k := k)) K) =
        canonicalClass (Scheme.IsCurveOver.isFunctionField (X := projectiveLine k))
          (isIntegrallyClosedIn_functionField k) ↔
      SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) K = -2 := by
  rw [SchemeWeilDivisor.divisorClass_equivFunctionFieldDivisor_eq_canonicalClass_iff,
    genus_eq_zero]
  simp

variable {k} {x : CodimensionOnePoint (projectiveLine k)}
  (hx : (projectiveLine k ↘ Spec (.of k)).residueDegree x = 1)

include hx

/-- **`-2 · [x]` is a canonical divisor of the projective line** for every point `x` of residue
degree one, for instance the point at infinity. It has degree `-2 = 2g - 2`. -/
theorem divisorClass_equivFunctionFieldDivisor_neg_two_zsmul_ofPoint :
    (Place.orderSystem (Scheme.IsCurveOver.isFunctionField (X := projectiveLine k))).divisorClass
        (SchemeWeilDivisor.equivFunctionFieldDivisor
          (Scheme.IsCurveOver.valuativeCriterion_existence k _)
          (Scheme.IsCurveOver.coheight_le_one (k := k)) ((-2 : ℤ) • WeilDivisor.ofPoint x)) =
      canonicalClass (Scheme.IsCurveOver.isFunctionField (X := projectiveLine k))
        (isIntegrallyClosedIn_functionField k) := by
  rw [divisorClass_equivFunctionFieldDivisor_eq_canonicalClass_iff, map_zsmul,
    SchemeWeilDivisor.relativeDegree_ofPoint, hx]
  norm_num

/-- **Serre duality on the projective line with `K = -2 · [x]`.** For a point `x` of residue
degree one, for instance the point at infinity, `H¹(ℙ¹_k, 𝒪(-2 · [x]))` is dual to
`H⁰(ℙ¹_k, 𝒪) = k`, so it is one-dimensional. -/
theorem finrank_cohomology_one_sheaf_neg_two_zsmul_ofPoint_eq_one :
    finrank k (Scheme.Modules.Cohomology
      (SchemeWeilDivisor.sheaf ((-2 : ℤ) • WeilDivisor.ofPoint x)) 1) = 1 :=
  SchemeWeilDivisor.finrank_cohomology_one_sheaf_eq_one_of_divisorClass_eq_canonicalClass _ _ _ _
    (divisorClass_equivFunctionFieldDivisor_neg_two_zsmul_ofPoint hx)

end TauCeti.AlgebraicGeometry.projectiveLine
