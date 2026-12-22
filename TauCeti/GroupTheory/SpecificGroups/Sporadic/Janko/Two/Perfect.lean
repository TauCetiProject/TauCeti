/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.IsPerfect
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Two.Basic
import TauCeti.Algebra.Group.Subgroup.Closure

/-!
# Perfectness of the second Janko permutation model

The canonical ATLAS permutation model `TauCeti.Sporadic.J2` on `100` points is perfect. Its two
generators `a` and `b` and their product have the pairwise coprime orders `2`, `3` and `7`
(`TauCeti.Sporadic.J2.orderOf_a`, `TauCeti.Sporadic.J2.orderOf_b` and
`TauCeti.Sporadic.J2.orderOf_a_mul_b`), so in the abelianization both generators are trivial
(`TauCeti.isPerfect_of_coprime_pow_eq_one`).

This concerns the permutation model. It uses neither the abstract presented group of `J₂` nor
the order of the model.

## Main results

* `TauCeti.Sporadic.isPerfect_J2`: the degree-100 permutation model is perfect.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, representation `J2G1-p100B0`,
  <https://brauer.maths.qmul.ac.uk/Atlas/v3/permrep/J2G1-p100B0>.
-/

public section

namespace TauCeti.Sporadic

namespace J2

/-- The copy of `a` in the carrier of the model has square `1`. -/
theorem mk_a_pow_two : (⟨a, a_mem⟩ : J2) ^ 2 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_mk, orderOf_a])

/-- The copy of `b` in the carrier of the model has cube `1`. -/
theorem mk_b_pow_three : (⟨b, b_mem⟩ : J2) ^ 3 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_mk, orderOf_b])

/-- The product of the copies of `a` and `b` in the carrier of the model has seventh power `1`. -/
theorem mk_a_mul_mk_b_pow_seven : ((⟨a, a_mem⟩ : J2) * ⟨b, b_mem⟩) ^ 7 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp
    (by rw [MulMemClass.mk_mul_mk, Subgroup.orderOf_mk, orderOf_a_mul_b])

end J2

/-- The canonical ATLAS permutation model of the second Janko group is perfect. -/
instance isPerfect_J2 : Group.IsPerfect J2 :=
  isPerfect_of_coprime_pow_eq_one
    (Subgroup.closure_pair_eq_top_of_eq_closure J2.a_mem J2.b_mem J2_def)
    J2.mk_a_pow_two J2.mk_b_pow_three J2.mk_a_mul_mk_b_pow_seven
    (by norm_num) (by norm_num) (by norm_num)

end TauCeti.Sporadic
