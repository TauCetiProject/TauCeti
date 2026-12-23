/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.RationalPoint.ClosedPoint.Smooth
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Basic
public import TauCeti.Data.Multiset.Weight
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import Mathlib.Data.Sym.NatCard

/-!
# Effective divisors of degree two over a field

A degree-two effective divisor on a curve is either an unordered pair of degree-one points,
possibly with repetition, or a degree-two point with multiplicity one.
On a smooth curve these are closed points, giving a count of effective divisors over a finite
field in terms of the counts of closed points of degrees one and two.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

section ResidueDegree

variable [LocallyOfFiniteType f] [RelativeDimensionLE 1 f]

/-- Effective divisors of relative degree two over a field classify as unordered pairs of
degree-one points or single degree-two points. The unordered pair includes doubled points. -/
noncomputable def equivSymSumResidueDegreeOfTwo :
    EffectiveDivisorOfRelativeDegree f 2 ≃
      Sym {x : CodimensionOnePoint X // f.residueDegree x = 1} 2 ⊕
        {x : CodimensionOnePoint X // f.residueDegree x = 2} :=
  (equivMultiset f 2).trans
    (Multiset.weightTwoEquiv (fun x : CodimensionOnePoint X ↦ f.residueDegree x)
      (fun x ↦ Nat.pos_of_ne_zero
        (f.residueDegree_ne_zero_of_isClosed (x.isClosed_singleton_of_relativeDimensionLE f)))).symm

/-- The multiplicity of a point in the pair branch is the number of its occurrences. -/
@[simp]
theorem equivSymSumResidueDegreeOfTwo_symm_inl_coeff [DecidableEq (CodimensionOnePoint X)]
    (s : Sym {x : CodimensionOnePoint X // f.residueDegree x = 1} 2)
    (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivSymSumResidueDegreeOfTwo f).symm (.inl s)).val x =
      ((s : Multiset {a : CodimensionOnePoint X // f.residueDegree a = 1}).map Subtype.val).count
        x := by
  unfold equivSymSumResidueDegreeOfTwo
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, equivMultiset_symm_apply_coeff,
    Multiset.weightTwoEquiv_inl_coe]

/-- The singleton branch assigns multiplicity one to its point and zero to all others. -/
@[simp]
theorem equivSymSumResidueDegreeOfTwo_symm_inr_coeff [DecidableEq (CodimensionOnePoint X)]
    (a : {x : CodimensionOnePoint X // f.residueDegree x = 2}) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivSymSumResidueDegreeOfTwo f).symm (.inr a)).val x =
      if x = a.val then 1 else 0 := by
  unfold equivSymSumResidueDegreeOfTwo
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, equivMultiset_symm_apply_coeff,
    Multiset.weightTwoEquiv_inr_coe, Multiset.count_singleton, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

end ResidueDegree

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

variable (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f]

/-- On a smooth curve, the degree-two effective Weil divisors are unordered pairs of rational
closed points or single closed points of degree two. -/
noncomputable def equivSymSumClosedPointsOfTwo :
    SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree f 2 ≃
      Sym (f.closedPointsOfDegree 1) 2 ⊕ f.closedPointsOfDegree 2 := by
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact (equivSymSumResidueDegreeOfTwo f).trans
    (Equiv.sumCongr (Sym.equivCongr (f.residueDegreeCodimensionOneEquivClosedPoints 1))
      (f.residueDegreeCodimensionOneEquivClosedPoints 2))

/-- The coefficient in the pair branch counts occurrences in the corresponding closed pair. -/
@[simp]
theorem equivSymSumClosedPointsOfTwo_symm_inl_coeff [DecidableEq (CodimensionOnePoint X)]
    (s : Sym (f.closedPointsOfDegree 1) 2) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivSymSumClosedPointsOfTwo f).symm (.inl s)).val x =
      ((s : Multiset (f.closedPointsOfDegree 1)).map fun a ↦
        ((f.residueDegreeCodimensionOneEquivClosedPoints 1).symm a).val).count x := by
  unfold equivSymSumClosedPointsOfTwo
  simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
    equivSymSumResidueDegreeOfTwo_symm_inl_coeff, Sym.equivCongr_symm_apply]
  rw [Sym.coe_map, Multiset.map_map]
  rfl

/-- The coefficient in the singleton branch is one at the chosen closed point. -/
@[simp]
theorem equivSymSumClosedPointsOfTwo_symm_inr_coeff [DecidableEq (CodimensionOnePoint X)]
    (a : f.closedPointsOfDegree 2) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivSymSumClosedPointsOfTwo f).symm (.inr a)).val x =
      if x = ((f.residueDegreeCodimensionOneEquivClosedPoints 2).symm a).val then 1 else 0 := by
  unfold equivSymSumClosedPointsOfTwo
  simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
    equivSymSumResidueDegreeOfTwo_symm_inr_coeff]

end SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

open SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

/-- Over a finite field the degree-two effective divisors are counted by choosing an unordered
pair, with repetition, of rational closed points or choosing a single degree-two point. -/
theorem card_effectiveDivisorOfRelativeDegree_two [Finite k]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [QuasiCompact f] :
    Nat.card (SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree f 2) =
      (f.closedPointCount 1 + 1).choose 2 + f.closedPointCount 2 := by
  classical
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Finite (f.closedPointsOfDegree 1) := f.finite_closedPointsOfDegree 1
  have : Finite (f.closedPointsOfDegree 2) := f.finite_closedPointsOfDegree 2
  rw [Nat.card_congr (equivSymSumClosedPointsOfTwo f), Nat.card_sum,
    (Nat.card_congr (Sym2.equivSym _)).symm.trans (Sym2.natCard _),
    f.closedPointCount_def 1, f.closedPointCount_def 2]

end TauCeti.AlgebraicGeometry
