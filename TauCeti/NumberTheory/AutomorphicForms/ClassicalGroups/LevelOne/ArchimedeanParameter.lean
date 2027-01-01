/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AutomorphicForms.ClassicalGroups.LevelOne.Weights
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.LocalFactors

/-!
# Archimedean parameters with a regular weight vector

An effective element `U` of the real Weil representation ring `K∞`
(`TauCeti.ClassFieldTheory.RealWeilRepRing`) on which `-1 ∈ ℂˣ` acts by a scalar has its doubled
weights all of one parity, so sorting them in decreasing order gives a symmetric weight vector
`TauCeti.ClassFieldTheory.RealWeilRepRing.weightVector` in `W_m`
(`TauCeti.ModularForm.ClassicalWeightVector`), for `m` the dimension of `U`. This is how
the archimedean parameter of a level-one algebraic cuspidal representation is recorded in
Chenevier–Taïbi.

The weights forget the split of the zero weight between the trivial character `1` and the sign
character `e`, and so do not determine `U` in general: `3 · 1` and `1 + 2e` have determinant one and
three zero weights. The main result of this file is that they do determine an effective `U` of
determinant one as soon as its weight vector is regular
(`TauCeti.ClassFieldTheory.RealWeilRepRing.eq_of_doubledWeights_eq_of_isRegular_of_det_eq_one`).
Indeed, the nonzero weights determine the coefficients of the `I_w`, and regularity allows the zero
weight at most once, or twice when the dimension is divisible by four. A single zero weight is `1`
or `e`, told apart by the determinant, so this part holds for any fixed determinant. A double zero
weight is `2 · 1`, `1 + e` or `2e`, and when all weights are integral and the dimension is divisible
by four, only `1 + e = I₀` has determinant one. This reconstruction, which uses no weight vector,
is `TauCeti.ClassFieldTheory.RealWeilRepRing.eq_of_doubledWeights_eq`, together with the examples
showing that its provisos are needed; this file translates its condition on the zero weight into
regularity of the weight vector.

## Main definitions

* `TauCeti.ClassFieldTheory.RealWeilRepRing.weightVector`: the weight vector of a class whose
  doubled weights have one parity, such as a genuine representation on which `-1` acts by a scalar.

## Main results

* `TauCeti.ClassFieldTheory.RealWeilRepRing.doubledWeights_weightVector`: the weight vector
  records the doubled weights; it is the only weight vector that does
  (`TauCeti.ClassFieldTheory.RealWeilRepRing.weightVector_eq_iff`).
* `TauCeti.ClassFieldTheory.RealWeilRepRing.eq_of_doubledWeights_eq_of_isRegular`: effective
  parameters with the same determinant and the same regular weight vector `w ∈ W_m` are equal,
  provided the determinant is one when `4 ∣ m`;
  `TauCeti.ClassFieldTheory.RealWeilRepRing.eq_of_doubledWeights_eq_of_isRegular_of_det_eq_one`
  is the case of determinant one.

## References

* G. Chenevier, O. Taïbi, *Discrete series multiplicities for classical groups over `ℤ` and
  level 1 algebraic cusp forms*, Publ. Math. IHÉS 131 (2020), §1.2 and §2.2.
-/

public noncomputable section

open LaurentPolynomial TauCeti.ModularForm

namespace TauCeti.ClassFieldTheory.RealWeilRepRing

/-! ### The weight vector -/

/-- The weight vector of a class whose doubled weights have the same parity: its doubled weights in
decreasing order (`TauCeti.ModularForm.ClassicalWeightVector.ofDoubledWeights`). It lies in `W_m`
for `m` the number of doubled weights. For a genuine representation, the parity condition says that
`-1` acts by a scalar (`IsNegOneScalar`), and `m` is the dimension (`card_doubledWeights`). -/
def weightVector (x : RealWeilRepRing) (hx : x.IsNegOneScalar) {m : ℕ}
    (hm : (doubledWeights x).card = m) : ClassicalWeightVector m :=
  .ofDoubledWeights (doubledWeights x) hm (map_neg_doubledWeights x) (isNegOneScalar_iff.1 hx)

/-- The weight vector records the doubled weights. -/
@[simp]
theorem doubledWeights_weightVector (x : RealWeilRepRing) (hx : x.IsNegOneScalar) {m : ℕ}
    (hm : (doubledWeights x).card = m) : (x.weightVector hx hm).doubledWeights = doubledWeights x :=
  ClassicalWeightVector.doubledWeights_ofDoubledWeights ..

/-- The weight vector is the only weight vector recording the doubled weights. -/
theorem weightVector_eq_iff {x : RealWeilRepRing} (hx : x.IsNegOneScalar) {m : ℕ}
    (hm : (doubledWeights x).card = m) {w : ClassicalWeightVector m} :
    x.weightVector hx hm = w ↔ w.doubledWeights = doubledWeights x :=
  ClassicalWeightVector.ofDoubledWeights_eq_iff

/-- If the doubled weights of `x` are those of a weight vector, then they have the same parity. -/
theorem isNegOneScalar_of_doubledWeights_eq {x : RealWeilRepRing} {m : ℕ}
    {w : ClassicalWeightVector m} (h : doubledWeights x = w.doubledWeights) :
    x.IsNegOneScalar := by
  rw [isNegOneScalar_iff, h]
  exact w.modEq_two_of_mem_doubledWeights

/-! ### Reconstruction from the weights -/

/-- Effective parameters with the same determinant and the same regular weight vector `w ∈ W_m`
are equal, provided the determinant is one when `4 ∣ m`. This is the case of
`eq_of_doubledWeights_eq` where the doubled weights are those of `w`, for instance
`w = x.weightVector hx hm` (`doubledWeights_weightVector`).
Neither proviso can be dropped: `3 · 1` and `1 + 2e` have the nonregular weight vector `(0, 0, 0)`,
and `2 · 1 + I₂` and `2e + I₂` have determinant `e` and the regular weight vector
`(1, 0, 0, -1)`. -/
theorem eq_of_doubledWeights_eq_of_isRegular {x y : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (hy : y ∈ effectiveCone) (hd : det x = det y) {m : ℕ} (hdx : 4 ∣ m → det x = 1)
    {w : ClassicalWeightVector m} (hw : w.IsRegular) (hxw : doubledWeights x = w.doubledWeights)
    (hyw : doubledWeights y = w.doubledWeights) : x = y := by
  refine eq_of_doubledWeights_eq hx hy hd (hxw.trans hyw.symm) ?_
  rw [hxw, ClassicalWeightVector.card_doubledWeights]
  by_cases h4 : 4 ∣ m
  · rcases (hw.count_zero_doubledWeights_le_two).lt_or_eq with h | h
    · exact .inl (by omega)
    · exact .inr ⟨h, isNegOneScalar_of_doubledWeights_eq hxw, h4, hdx h4⟩
  · exact .inl (hw.count_zero_doubledWeights_le_one h4)

/-- Effective parameters of determinant one with the same regular weight vector are equal: a
regular weight vector determines the parameter. -/
theorem eq_of_doubledWeights_eq_of_isRegular_of_det_eq_one {x y : RealWeilRepRing}
    (hx : x ∈ effectiveCone) (hy : y ∈ effectiveCone) (hdx : det x = 1) (hdy : det y = 1)
    {m : ℕ} {w : ClassicalWeightVector m} (hw : w.IsRegular)
    (hxw : doubledWeights x = w.doubledWeights) (hyw : doubledWeights y = w.doubledWeights) :
    x = y :=
  eq_of_doubledWeights_eq_of_isRegular hx hy (hdx.trans hdy.symm) (fun _ ↦ hdx) hw hxw hyw

/-! ### Examples -/

-- `1 + e + I₂ = I₀ + I₂` has the regular weight vector `(1, 0, 0, -1)`, of doubled coordinates
-- `(2, 0, 0, -2)`, and determinant one.
example : doubledWeights (1 + sign + ind 2) = {2, 0, 0, -2} ∧ det (1 + sign + ind 2) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [doubledWeights_add (add_mem one_mem_effectiveCone sign_mem_effectiveCone)
      (ind_mem_effectiveCone 2), doubledWeights_add one_mem_effectiveCone sign_mem_effectiveCone]
    simp only [doubledWeights_one, doubledWeights_sign, doubledWeights_ind]
    decide
  · rw [AddChar.map_add_eq_mul, det_one_add_sign, det_ind_of_even even_two, sign_mul_self]

-- `-1` acts on it by a scalar, so it has a `weightVector`.
example : (1 + sign + ind 2).IsNegOneScalar := by
  rw [isNegOneScalar_add_iff (add_mem one_mem_effectiveCone sign_mem_effectiveCone)
    (ind_mem_effectiveCone 2), isNegOneScalar_add_iff one_mem_effectiveCone sign_mem_effectiveCone,
    doubledWeights_add one_mem_effectiveCone sign_mem_effectiveCone]
  simp only [isNegOneScalar_one, isNegOneScalar_sign, isNegOneScalar_ind, doubledWeights_one,
    doubledWeights_sign, doubledWeights_ind]
  decide

end TauCeti.ClassFieldTheory.RealWeilRepRing
