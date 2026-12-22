/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting

/-!
# The degree image and quotient at a weight-one base point

This file gives the weight-one counterparts of the general degree-image and degree-quotient
results of `TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic`, using the splitting theory of
`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting`. These corollaries specialise to a
weight-one base point: the range statement restates the surjectivity proved in
`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting` as an equality of subgroups, and the
inverse of `classGroupQuotientPicZeroEquivInt` at a weight-one base point is computed explicitly
as `n ↦ [n • x₀]` using the splitting section.

`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic` computes the image of the descended
weighted degree unconditionally,
`(weightedDegreeClass w h).range = AddSubgroup.closure (Set.range w)`, and identifies the degree
quotient `Cl(X) ⧸ Pic⁰` with that image. Those results are independent of the weight-one splitting;
this file adds the corollaries that *do* use it.
`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting` shows that a weight-one base point makes
the descended weighted degree *surjective*, with the degree section `n ↦ n • [x₀]` as an explicit
right inverse. So:

* `weightedDegreeClass_range_eq_top_of_weight_one` restates surjectivity at the `AddSubgroup`
  level as `(weightedDegreeClass w h).range = ⊤`, the weight-one special case of the general
  `weightedDegreeClass_range_eq_top`;
* `classGroupQuotientPicZeroEquivInt_symm_apply_of_weight_one` computes the inverse of the
  degree quotient `classGroupQuotientPicZeroEquivInt : Cl(X) ⧸ Pic⁰ ≃+ ℤ` at a weight-one base
  point through that right inverse: it sends `n` to the class of `n • [x₀]`.

This file reuses `classGroupQuotientPicZeroEquivInt` and `classGroupQuotientPicZeroEquivInt_mk`
from `TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Image.Basic`, together with `degreeSection`,
`weightedDegreeClass_surjective` and `weightedDegreeClass_degreeSection_of_weight_one` from
`TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Splitting`.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X : Type*} {G : Type*} [AddCommGroup G] (S : OrderSystem X G)

namespace OrderSystem

/-- With a weight-one base point the descended weighted degree hits all of `ℤ`; this is the
weight-one specialization of `weightedDegreeClass_range_eq_top`. -/
lemma weightedDegreeClass_range_eq_top_of_weight_one (w : X → ℤ) (h : S.IsWeightedDegreeZero w)
    {x₀ : X} (hx₀ : w x₀ = 1) : (weightedDegreeClass w h).range = ⊤ := by
  exact AddMonoidHom.range_eq_top.mpr (S.weightedDegreeClass_surjective w h hx₀)

/-- **The degree quotient at a weight-one base point.** With a weight-one base point the degree
section `n ↦ n • [x₀]` is a right inverse of the descended weighted degree, so the inverse of
`classGroupQuotientPicZeroEquivInt : Cl(X) ⧸ Pic⁰ ≃+ ℤ` sends `n` to the class of `n • [x₀]`. -/
lemma classGroupQuotientPicZeroEquivInt_symm_apply_of_weight_one (w : X → ℤ)
    (h : S.IsWeightedDegreeZero w) {x₀ : X} (hx₀ : w x₀ = 1) (n : ℤ) :
    (S.classGroupQuotientPicZeroEquivInt w h (S.weightedDegreeClass_surjective w h hx₀)).symm n =
      QuotientAddGroup.mk (S.degreeSection x₀ n) := by
  rw [AddEquiv.symm_apply_eq, classGroupQuotientPicZeroEquivInt_mk,
    S.weightedDegreeClass_degreeSection_of_weight_one w h hx₀ n]

end OrderSystem

end WeilDivisor

end AlgebraicGeometry

end TauCeti
