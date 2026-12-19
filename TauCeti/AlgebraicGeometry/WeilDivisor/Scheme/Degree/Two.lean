/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Basic
public import TauCeti.Data.Multiset.Weight
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

/-!
# Effective divisors of degree two over a field

A degree-two effective divisor on a curve is either an unordered pair of degree-one points,
possibly with repetition, or a degree-two point with multiplicity one.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

variable [LocallyOfFiniteType f] [RelativeDimensionLE 1 f]

/-- Effective divisors of relative degree two over a field classify as unordered pairs of
degree-one points or single degree-two points. The unordered pair includes doubled points. -/
noncomputable def equivSymSumResidueDegree :
    EffectiveDivisorOfRelativeDegree f 2 ≃
      Sym {x : CodimensionOnePoint X // f.residueDegree x = 1} 2 ⊕
        {x : CodimensionOnePoint X // f.residueDegree x = 2} :=
  (equivMultiset f 2).trans
    (Multiset.weightTwoEquiv (fun x : CodimensionOnePoint X ↦ f.residueDegree x)
      (fun x ↦ Nat.pos_of_ne_zero
        (f.residueDegree_ne_zero_of_isClosed (x.isClosed_singleton_of_relativeDimensionLE f)))).symm

/-- The multiplicity of a point in the pair branch is the number of its occurrences. -/
@[simp]
theorem equivSymSumResidueDegree_symm_inl_coeff [DecidableEq (CodimensionOnePoint X)]
    (s : Sym {x : CodimensionOnePoint X // f.residueDegree x = 1} 2)
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivSymSumResidueDegree f).symm (.inl s)).val x =
      (s.val.map Subtype.val).count x := by
  unfold equivSymSumResidueDegree
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, equivMultiset_symm_apply_coeff,
    Multiset.weightTwoEquiv_inl_coe]

/-- The singleton branch assigns multiplicity one to its point and zero to all others. -/
@[simp]
theorem equivSymSumResidueDegree_symm_inr_coeff [DecidableEq (CodimensionOnePoint X)]
    (a : {x : CodimensionOnePoint X // f.residueDegree x = 2}) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivSymSumResidueDegree f).symm (.inr a)).val x =
      if x = a.val then 1 else 0 := by
  unfold equivSymSumResidueDegree
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, equivMultiset_symm_apply_coeff,
    Multiset.weightTwoEquiv_inr_coe, Multiset.count_singleton, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree
