/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Order.Preorder.Finsupp

/-!
# The order on Weil divisors and the positive/negative part decomposition

This file extends the formal Weil divisor API (`TauCeti.AlgebraicGeometry.WeilDivisor.Basic`) by
recording the lattice-ordered-group structure of formal divisors and the canonical decomposition of
a divisor into its effective positive and negative parts.

The point set `X →₀ ℤ` already carries the coefficientwise partial order, the lattice
operations `⊔`/`⊓`, and (because `ℤ` is an ordered group) the lattice-ordered-group positive and
negative parts `D⁺` and `D⁻` from Mathlib. The contribution here is to connect that order with
the divisor vocabulary already in place: the coefficientwise reading of `D ≤ E`, and the
decomposition of every divisor as `D = D⁺ - D⁻` with `D⁺`, `D⁻` effective (nonnegative) of
disjoint support. We read off
the consequences for the unweighted and weighted degree maps and compute the decomposition of
the basic degree-zero divisors `[x] - [y]`.

This reuses Mathlib's lattice-ordered-group `posPart`/`negPart` API
(`Mathlib.Algebra.Order.Group.PosPart`) and the coefficientwise order and lattice on finitely
supported functions (`Mathlib.Order.Preorder.Finsupp`, `Mathlib.Data.Finsupp.Order`); no
external mathematics is vendored.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X Y : Type*}

/-! ### The coefficientwise order -/

/-- One Weil divisor is `≤` another exactly when it is so coefficientwise. -/
lemma le_iff {D E : WeilDivisor X} : D ≤ E ↔ ∀ x, coeff D x ≤ coeff E x :=
  Finsupp.le_def

/-- The coefficientwise order projects to coefficients: `D ≤ E` gives `coeff D x ≤ coeff E x`. -/
lemma coeff_le_coeff {D E : WeilDivisor X} (h : D ≤ E) (x : X) : coeff D x ≤ coeff E x :=
  le_iff.mp h x

/-- A negative integer multiple of a point divisor is strictly negative. -/
lemma zsmul_ofPoint_lt_zero (x : X) {n : ℤ} (hn : n < 0) : n • ofPoint x < 0 := by
  rw [← single_eq_zsmul_ofPoint]
  exact lt_of_le_of_ne (Finsupp.single_nonpos.mpr hn.le)
    (mt Finsupp.single_eq_zero.mp hn.ne)

/-- Adding a point to a divisor gives a larger divisor. -/
lemma le_add_ofPoint (D : WeilDivisor X) (x : X) : D ≤ D + ofPoint x :=
  le_add_of_nonneg_right (ofPoint_nonneg x)

/-- Adding a point at which `D` is strictly below `E` keeps `D` below `E`. -/
lemma add_ofPoint_le_of_coeff_lt {D E : WeilDivisor X} (h : D ≤ E) {x : X}
    (hx : coeff D x < coeff E x) : D + ofPoint x ≤ E :=
  le_iff.mpr fun y ↦ by
    rcases eq_or_ne y x with rfl | hy
    · rw [coeff_add, coeff_ofPoint_self]
      omega
    · rw [coeff_add, coeff_ofPoint_of_ne hy, add_zero]
      exact coeff_le_coeff h y

/-- Removing one copy of a point at which an effective divisor has positive coefficient keeps it
effective. -/
lemma sub_ofPoint_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) {x : X} (hx : 0 < coeff D x) :
    0 ≤ D - ofPoint x :=
  sub_nonneg.mpr (zero_add (ofPoint x) ▸ add_ofPoint_le_of_coeff_lt hD (by rwa [coeff_zero]))

/-- An effective divisor bounded by a point divisor is zero if its coefficient there is zero. -/
lemma eq_zero_of_le_ofPoint_of_coeff_eq_zero {D : WeilDivisor X} (hD : 0 ≤ D) {x : X}
    (hle : D ≤ ofPoint x) (hx : coeff D x = 0) : D = 0 := by
  refine le_antisymm (le_iff.mpr fun y ↦ ?_) hD
  rcases eq_or_ne y x with rfl | hy
  · rw [hx, coeff_zero]
  · simpa only [coeff_ofPoint_of_ne hy, coeff_zero] using coeff_le_coeff hle y

/-! ### Lattice operations -/

/-- The coefficient of a pointwise maximum is the maximum of the coefficients. -/
@[simp]
lemma coeff_sup (D E : WeilDivisor X) (x : X) :
    coeff (D ⊔ E) x = coeff D x ⊔ coeff E x :=
  Finsupp.sup_apply D E x

/-- The coefficient of a pointwise minimum is the minimum of the coefficients. -/
@[simp]
lemma coeff_inf (D E : WeilDivisor X) (x : X) :
    coeff (D ⊓ E) x = coeff D x ⊓ coeff E x :=
  Finsupp.inf_apply D E x

/-- Removing the infimum from each of two Weil divisors leaves disjoint residual divisors. -/
lemma sub_inf_inf_sub_inf_eq_zero (D E : WeilDivisor X) : ((D - D ⊓ E) ⊓ (E - D ⊓ E)) = 0 := by
  rw [← inf_sub, sub_self]

/-! ### Positive and negative parts -/

/-- The coefficient of the positive part is the positive part of the coefficient. -/
@[simp]
lemma coeff_posPart (D : WeilDivisor X) (x : X) : coeff D⁺ x = coeff D x ⊔ 0 := by
  rw [posPart_def, coeff_sup, coeff_zero]

/-- The coefficient of the negative part is the negative part of the coefficient. -/
@[simp]
lemma coeff_negPart (D : WeilDivisor X) (x : X) : coeff D⁻ x = -coeff D x ⊔ 0 := by
  rw [negPart_def, coeff_sup, coeff_neg, coeff_zero]

/-- The positive and negative parts of a Weil divisor have disjoint supports: no point carries
both a positive and a negative coefficient. -/
lemma support_posPart_disjoint_negPart (D : WeilDivisor X) :
    Disjoint D⁺.support D⁻.support := by
  rw [Finset.disjoint_left]
  intro x hxp hxn
  rw [Finsupp.mem_support_iff] at hxp hxn
  have hinf : coeff D⁺ x ⊓ coeff D⁻ x = 0 := by
    rw [← coeff_inf, posPart_inf_negPart_eq_zero, coeff_zero]
  rcases le_total (coeff D⁺ x) (coeff D⁻ x) with h | h
  · exact hxp (by rwa [inf_eq_left.mpr h] at hinf)
  · exact hxn (by rwa [inf_eq_right.mpr h] at hinf)

/-! ### Degree of the decomposition -/

/-- The weighted degree splits over the positive/negative part decomposition. -/
lemma weightedDegree_posPart_sub_weightedDegree_negPart (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w D⁺ - weightedDegree w D⁻ = weightedDegree w D := by
  rw [← map_sub, _root_.posPart_sub_negPart D]

/-- The unweighted degree splits over the positive/negative part decomposition. -/
lemma degree_posPart_sub_degree_negPart (D : WeilDivisor X) :
    degree D⁺ - degree D⁻ = degree D := by
  simp only [← weightedDegree_one_eq_degree]
  exact weightedDegree_posPart_sub_weightedDegree_negPart _ D

/-! ### The decomposition of a point difference -/

/-- For distinct points the positive part of `[x] - [y]` is the point divisor `[x]`. -/
lemma posPart_pointDifference {x y : X} (h : x ≠ y) : (pointDifference x y)⁺ = ofPoint x := by
  classical
  ext z
  rw [coeff_posPart, coeff_pointDifference]
  rcases eq_or_ne z x with rfl | hzx
  · rw [ite_eq_left rfl, ite_eq_right h, coeff_ofPoint_self, sub_zero]
    exact sup_eq_left.mpr zero_le_one
  · rw [ite_eq_right hzx, coeff_ofPoint_of_ne hzx]
    rcases eq_or_ne z y with rfl | hzy
    · rw [ite_eq_left rfl, zero_sub]
      exact sup_eq_right.mpr (neg_nonpos.mpr zero_le_one)
    · rw [ite_eq_right hzy, sub_zero]
      exact sup_idem 0

/-- For distinct points the negative part of `[x] - [y]` is the point divisor `[y]`. -/
lemma negPart_pointDifference {x y : X} (h : x ≠ y) : (pointDifference x y)⁻ = ofPoint y := by
  have hneg : -pointDifference x y = pointDifference y x := by
    rw [pointDifference, pointDifference, neg_sub]
  rw [← posPart_neg, hneg, posPart_pointDifference h.symm]

end WeilDivisor

end AlgebraicGeometry

end TauCeti
