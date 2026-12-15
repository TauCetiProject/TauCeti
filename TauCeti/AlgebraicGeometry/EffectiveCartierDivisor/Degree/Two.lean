/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.FieldPoints
public import TauCeti.AlgebraicGeometry.RationalPoint.ClosedPoint.Smooth
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Two
import Mathlib.Data.Sym.Card

/-!
# Degree-two divisor points on smooth curves

For a proper smooth relative curve, a field-valued point of the degree-two divisor functor
is an unordered pair of rational closed points on the fiber, with repetition permitted,
or a single closed point of residue degree two. Over a finite field this gives a decomposition
of the number of degree-two divisors into the two corresponding counts.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

variable (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f]

/-- On a smooth curve, the degree-two effective Weil divisors are unordered pairs of rational
closed points or single closed points of degree two. -/
noncomputable def equivSymSumClosedPoints :
    SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree f 2 ≃
      Sym (f.closedPointsOfDegree 1) 2 ⊕ f.closedPointsOfDegree 2 := by
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact (equivSymSumResidueDegree f).trans
    (Equiv.sumCongr (Sym.equivCongr (f.residueDegreeCodimensionOneEquivClosedPoints 1))
      (f.residueDegreeCodimensionOneEquivClosedPoints 2))

/-- The coefficient in the pair branch counts occurrences in the corresponding closed pair. -/
@[simp]
theorem equivSymSumClosedPoints_symm_inl_coeff [DecidableEq (CodimensionOnePoint X)]
    (s : Sym (f.closedPointsOfDegree 1) 2) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivSymSumClosedPoints f).symm (.inl s)).val x =
      (s.val.map fun a ↦
        ((f.residueDegreeCodimensionOneEquivClosedPoints 1).symm a).val).count x := by
  unfold equivSymSumClosedPoints
  simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
    equivSymSumResidueDegree_symm_inl_coeff, Sym.equivCongr_symm_apply]
  have hmap : (s.map (f.residueDegreeCodimensionOneEquivClosedPoints 1).symm).val =
      s.val.map (f.residueDegreeCodimensionOneEquivClosedPoints 1).symm := Sym.coe_map s _
  rw [hmap, Multiset.map_map]
  rfl

/-- The coefficient in the singleton branch is one at the chosen closed point. -/
@[simp]
theorem equivSymSumClosedPoints_symm_inr_coeff [DecidableEq (CodimensionOnePoint X)]
    (a : f.closedPointsOfDegree 2) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff ((equivSymSumClosedPoints f).symm (.inr a)).val x =
      if x = ((f.residueDegreeCodimensionOneEquivClosedPoints 2).symm a).val then 1 else 0 := by
  unfold equivSymSumClosedPoints
  simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
    equivSymSumResidueDegree_symm_inr_coeff]

end SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

open SchemeWeilDivisor.EffectiveDivisorOfRelativeDegree

section FieldPoints

variable {S Y : Scheme.{u}} (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (g : Spec (.of k) ⟶ S)

/-- The degree-two divisor functor over a field-valued base point is classified by the two
possible kinds of degree-two cycle on the resulting smooth curve. -/
noncomputable def relativeEffectiveCartierDegreeTwoFieldEquiv :
    (relativeEffectiveCartierDegreeSubfunctor f 2).toFunctor.obj (op (Over.mk g)) ≃
      Sym ((pullback.fst g f).closedPointsOfDegree 1) 2 ⊕
        (pullback.fst g f).closedPointsOfDegree 2 :=
  (relativeEffectiveCartierDegreeFieldEquiv f g 2).trans (Equiv.trans
    (equivFinsupp (pullback.fst g f) 2).symm (equivSymSumClosedPoints (pullback.fst g f)))

/-- The multiplicity at a point of the fiber counts its occurrences in the closed pair. -/
-- Match the resulting quotient length before simp unfolds the field point object.
@[simp↓]
theorem relativeEffectiveCartierDegreeTwoFieldEquiv_symm_inl_apply
    [DecidableEq (CodimensionOnePoint (pullback g f))]
    (s : Sym ((pullback.fst g f).closedPointsOfDegree 1) 2)
    (x : CodimensionOnePoint (pullback g f)) :
    (Module.length ((pullback g f).presheaf.stalk x.val)
      ((pullback g f).presheaf.stalk x.val ⧸
        ((relativeEffectiveCartierDegreeTwoFieldEquiv f g).symm (.inl s)).val.val.stalkIdeal
          x.val)).toNat =
      (s.val.map (fun a ↦
        (((pullback.fst g f).residueDegreeCodimensionOneEquivClosedPoints 1).symm a).val)).count
          x := by
  rw [← relativeEffectiveCartierDegreeFieldEquiv_apply]
  unfold relativeEffectiveCartierDegreeTwoFieldEquiv
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, equivFinsupp_apply,
    equivSymSumClosedPoints_symm_inl_coeff, Int.toNat_natCast]

/-- The singleton branch has multiplicity one at the chosen point and zero elsewhere. -/
@[simp↓]
theorem relativeEffectiveCartierDegreeTwoFieldEquiv_symm_inr_apply
    [DecidableEq (CodimensionOnePoint (pullback g f))]
    (a : (pullback.fst g f).closedPointsOfDegree 2) (x : CodimensionOnePoint (pullback g f)) :
    (Module.length ((pullback g f).presheaf.stalk x.val)
      ((pullback g f).presheaf.stalk x.val ⧸
        ((relativeEffectiveCartierDegreeTwoFieldEquiv f g).symm (.inr a)).val.val.stalkIdeal
          x.val)).toNat =
      if x = (((pullback.fst g f).residueDegreeCodimensionOneEquivClosedPoints 2).symm a).val then
        1 else 0 := by
  rw [← relativeEffectiveCartierDegreeFieldEquiv_apply]
  unfold relativeEffectiveCartierDegreeTwoFieldEquiv
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, equivFinsupp_apply,
    equivSymSumClosedPoints_symm_inr_coeff, apply_ite Int.toNat, Int.toNat_one, Int.toNat_zero]

end FieldPoints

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
  let := Fintype.ofFinite (f.closedPointsOfDegree 1)
  rw [Nat.card_congr (equivSymSumClosedPoints f), Nat.card_sum]
  have hpair : Nat.card (Sym (f.closedPointsOfDegree 1) 2) =
      (f.closedPointCount 1 + 1).choose 2 := by
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, f.closedPointCount_def,
      Nat.card_eq_fintype_card]
    norm_num
  rw [hpair, f.closedPointCount_def 2]

end TauCeti.AlgebraicGeometry
