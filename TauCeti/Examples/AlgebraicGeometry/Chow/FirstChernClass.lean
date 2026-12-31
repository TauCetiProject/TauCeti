/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ClassGroup
public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Picard.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

/-!
# Examples of the first Chern class on curves

Worked cases of the first Chern class `c₁(L) ∩ - : CH_1(X) → CH_0(X)` on curves over a field.

* On the projective line `ℙ¹_k` over a field `k`, `deg (c₁(𝒪(m)) ∩ [ℙ¹]) = m` for every integer `m`
  (`degree_c1_twistingSheafClass`), since the degree of `c₁(L) ∩ [X]` on a curve is the
  Euler-characteristic degree of `L`
  (`TauCeti.AlgebraicGeometry.Chow.degree_c1_single_genericPoint`).
* On an elliptic curve `E` over a field `K`, `c₁(𝒪(P - Q)) ∩ [E] ≠ 0` in `CH_0(E)` for distinct
  `K`-points `P ≠ Q` (`c1_toLineBundleClass_ofPoint_sub_ne_zero`), although its degree is zero. The
  line bundle `𝒪(P - Q)` is not trivial, since the Picard group of `E` is `ℤ × E(K)` by degree and
  Abel–Jacobi class (`WeierstrassCurve.projModelPicardAddEquiv`), and on the normal curve `E` the
  class `c₁(L) ∩ [E]` vanishes only for trivial `L`
  (`TauCeti.AlgebraicGeometry.Chow.c1_single_genericPoint_eq_zero_iff`). Over an algebraically
  closed field every closed point of `E` is a `K`-point, so this covers all pairs of distinct closed
  points there.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.5.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry.Chow.FirstChernClassExample

universe u

/-! ### The projective line -/

section ProjectiveLine

variable (k : Type u) [Field k]

/-- **`deg (c₁(𝒪(m)) ∩ [ℙ¹]) = m`**: on the projective line over a field `k`, the zero-cycle class
`c₁(𝒪(m)) ∩ [ℙ¹_k]` has degree `m`. -/
theorem degree_c1_twistingSheafClass [DecidableEq (projectiveLine k)] (m : ℤ) :
    ChowGroup.degree k (projectiveLine k) (c1 k 0 (projectiveLine.twistingSheafClass k m)
      (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint (projectiveLine k)) 1,
        single_mem_cyclesOfDimension
          (genericPoint_mem_pointsOfDimension_of_isCurveOver k (projectiveLine k)) 1⟩)) = m := by
  rw [degree_c1_single_genericPoint, projectiveLine.eulerDegree_twistingSheafClass]

end ProjectiveLine

/-! ### Elliptic curves -/

section EllipticCurve

open WeilDivisor

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

open scoped Classical in
/-- **`c₁(𝒪(P - Q)) ∩ [E] ≠ 0`**: on an elliptic curve `E` over a field `K`, the zero-cycle class
`c₁(𝒪(P - Q)) ∩ [E]` of the line bundle of the divisor `P - Q` of two distinct `K`-points is not
zero. -/
theorem c1_toLineBundleClass_ofPoint_sub_ne_zero {P Q : W.toAffine.Point} (hPQ : P ≠ Q) :
    c1 K 0 (SchemeWeilDivisor.toLineBundleClass Fact.out
        (ofPoint (W.projModelDegreeOnePoint P).val - ofPoint (W.projModelDegreeOnePoint Q).val))
      (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint W.projModel) 1,
        single_mem_cyclesOfDimension
          (genericPoint_mem_pointsOfDimension_of_isCurveOver K W.projModel) 1⟩) ≠ 0 := by
  have : IsNormalScheme W.projModel := .of_forall_coheight_le_one Fact.out
  rw [Ne, c1_single_genericPoint_eq_zero_iff K
      (genericPoint_mem_pointsOfDimension_of_isCurveOver K W.projModel), sub_eq_add_neg,
    SchemeWeilDivisor.toLineBundleClass_add, SchemeWeilDivisor.toLineBundleClass_neg,
    mul_inv_eq_one]
  -- The Picard group of `E` is `ℤ × E(K)`, where `𝒪(P)` has coordinates `(1, P)`.
  intro h
  exact hPQ (by
    simpa using congrArg (fun c ↦ (W.projModelPicardAddEquiv (Additive.ofMul c)).2) h)

end EllipticCurve

end TauCeti.AlgebraicGeometry.Chow.FirstChernClassExample
