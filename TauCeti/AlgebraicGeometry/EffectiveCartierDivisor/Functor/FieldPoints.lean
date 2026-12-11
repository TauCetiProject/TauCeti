/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Curve
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Functor.Basic

/-!
# Field-valued effective Cartier divisors on smooth curves

A field-valued point of the relative effective Cartier divisor functor on a quasi-compact smooth
curve is determined by its closed-point multiplicities on the corresponding fibre.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

open EffectiveCartierDivisor

variable {S X : Scheme.{u}} (f : X ⟶ S)
  {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)

variable [QuasiCompact f] [SmoothOfRelativeDimension 1 f]

local instance : Smooth f := SmoothOfRelativeDimension.smooth 1 f

/-- Field-valued relative effective Cartier divisors on a quasi-compact smooth relative
curve correspond to the closed point multiplicities on the base-changed curve. -/
def relativeEffectiveCartierFieldEquivMultiplicities :
    ((relativeEffectiveCartierSubfunctor f).obj (Opposite.op (Over.mk g))) ≃
      (CodimensionOnePoint (pullback g f) →₀ ℕ) :=
  (relativeEffectiveCartierFieldEquiv f g).trans (equivMultiplicities (pullback.fst g f))

/-- The field-point equivalence reads the multiplicities of the corresponding fibre ideal. -/
@[simp]
theorem relativeEffectiveCartierFieldEquivMultiplicities_apply
    (I : (relativeEffectiveCartierSubfunctor f).obj (Opposite.op (Over.mk g))) :
    relativeEffectiveCartierFieldEquivMultiplicities f g I =
      multiplicities (pullback.fst g f) (relativeEffectiveCartierFieldEquiv f g I).property := by
  rw [relativeEffectiveCartierFieldEquivMultiplicities, Equiv.trans_apply,
    equivMultiplicities_apply]

/-- The inverse field-point equivalence gives the ideal with the prescribed multiplicities. -/
@[simp↓]
theorem relativeEffectiveCartierFieldEquivMultiplicities_symm_apply_coe
    (D : CodimensionOnePoint (pullback g f) →₀ ℕ) :
    ((relativeEffectiveCartierFieldEquivMultiplicities f g).symm D).val =
      idealSheafOfMultiplicities D := by
  rw [relativeEffectiveCartierFieldEquivMultiplicities, Equiv.symm_trans_apply,
    relativeEffectiveCartierFieldEquiv_symm_apply_coe, equivMultiplicities_symm_apply_coe]

end

end TauCeti.AlgebraicGeometry
