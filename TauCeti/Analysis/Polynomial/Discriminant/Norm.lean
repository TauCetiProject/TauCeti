/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The norm of the discriminant of a split polynomial

The discriminant of a polynomial that splits over a normed field is, up to sign, a power of the
leading coefficient times the product of the differences of its roots over ordered pairs. This file
states that identity in norm.

## Main results

* `Polynomial.Splits.norm_discr_eq_mul_norm_prod`: `‖f.discr‖` is
  `‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2)` times the norm of the product of `x - y` over the
  ordered pairs of roots at distinct positions.
-/

public section

namespace Polynomial.Splits

variable {K : Type*} [NormedField K] [DecidableEq K]

/-- If `f` splits over a normed field, then `‖f.discr‖` is
`‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2)` times the norm of the product of `x - y` over the
ordered pairs of roots of `f` at distinct positions. -/
theorem norm_discr_eq_mul_norm_prod {f : K[X]} (hf : f.Splits) :
    ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * f.natDegree - 2) *
      ‖(f.roots.map fun x ↦ ((f.roots.erase x).map fun y ↦ x - y).prod).prod‖ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · have h0 : (0 : K[X]).discr = 1 := by rw [← C_0, discr_C]
    simp [h0]
  have hdeg : (f.roots.map fun x ↦ X - C x).prod.natDegree = f.natDegree := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hf.natDegree_eq_card_roots]
  conv_lhs => rw [hf.eq_prod_roots]
  rw [discr_C_mul _ (leadingCoeff_ne_zero.2 hf0), hdeg,
    Multiset.prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr]
  simp

end Polynomial.Splits
