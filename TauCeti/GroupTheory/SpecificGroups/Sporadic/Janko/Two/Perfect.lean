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

/-- The canonical ATLAS permutation model of the second Janko group is perfect. -/
instance isPerfect_J2 : Group.IsPerfect J2 := by
  refine isPerfect_of_coprime_pow_eq_one (x := ⟨J2.a, J2.a_mem⟩) (y := ⟨J2.b, J2.b_mem⟩)
    (a := 2) (b := 3) (c := 7)
    (Subgroup.closure_pair_eq_top_of_eq_closure J2.a_mem J2.b_mem J2_def)
    (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_) (by norm_num) (by norm_num) (by norm_num)
  · rw [Subgroup.coe_pow, Subgroup.coe_one, ← J2.orderOf_a]
    exact pow_orderOf_eq_one _
  · rw [Subgroup.coe_pow, Subgroup.coe_one, ← J2.orderOf_b]
    exact pow_orderOf_eq_one _
  · rw [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_one, ← J2.orderOf_a_mul_b]
    exact pow_orderOf_eq_one _

end TauCeti.Sporadic
