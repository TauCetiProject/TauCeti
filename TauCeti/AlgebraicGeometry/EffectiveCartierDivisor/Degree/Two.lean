/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.FieldPoints
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Two

/-!
# Degree-two divisor points on smooth curves

For a proper smooth relative curve, a field-valued point of the degree-two divisor functor
is an unordered pair of rational closed points on the fiber, with repetition permitted,
or a single closed point of residue degree two.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k]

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
    (equivFinsupp (pullback.fst g f) 2).symm (equivSymSumClosedPointsOfTwo (pullback.fst g f)))

/-- The multiplicity at a point of the fiber counts its occurrences in the closed pair. -/
-- Match the resulting quotient length before simp unfolds the field point object.
@[simp↓]
theorem relativeEffectiveCartierDegreeTwoFieldEquiv_symm_inl_length_quotient_stalkIdeal_toNat
    [DecidableEq (CodimensionOnePoint (pullback g f))]
    (s : Sym ((pullback.fst g f).closedPointsOfDegree 1) 2)
    (x : CodimensionOnePoint (pullback g f)) :
    (Module.length ((pullback g f).presheaf.stalk x.val)
      ((pullback g f).presheaf.stalk x.val ⧸
        ((relativeEffectiveCartierDegreeTwoFieldEquiv f g).symm (.inl s)).val.val.stalkIdeal
          x.val)).toNat =
      ((s : Multiset ((pullback.fst g f).closedPointsOfDegree 1)).map (fun a ↦
        (((pullback.fst g f).residueDegreeCodimensionOneEquivClosedPoints 1).symm a).val)).count
          x := by
  rw [← relativeEffectiveCartierDegreeFieldEquiv_apply]
  unfold relativeEffectiveCartierDegreeTwoFieldEquiv
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, equivFinsupp_apply,
    equivSymSumClosedPointsOfTwo_symm_inl_coeff, Int.toNat_natCast]

/-- The singleton branch has multiplicity one at the chosen point and zero elsewhere. -/
@[simp↓]
theorem relativeEffectiveCartierDegreeTwoFieldEquiv_symm_inr_length_quotient_stalkIdeal_toNat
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
    equivSymSumClosedPointsOfTwo_symm_inr_coeff, apply_ite Int.toNat, Int.toNat_one, Int.toNat_zero]

/-- The number of degree-two effective Cartier divisors over a finite field-valued base
point is the number of unordered pairs of rational closed points on the fiber, with
repetition, plus the number of its degree-two closed points. -/
theorem card_relativeEffectiveCartierDegreeSubfunctor_two_obj [Finite k] :
    Nat.card ((relativeEffectiveCartierDegreeSubfunctor f 2).toFunctor.obj (op (Over.mk g))) =
      ((pullback.fst g f).closedPointCount 1 + 1).choose 2 +
        (pullback.fst g f).closedPointCount 2 := by
  rw [Nat.card_congr ((relativeEffectiveCartierDegreeFieldEquiv f g 2).trans
    (equivFinsupp (pullback.fst g f) 2).symm)]
  exact card_effectiveDivisorOfRelativeDegree_two (pullback.fst g f)

end FieldPoints

end TauCeti.AlgebraicGeometry
