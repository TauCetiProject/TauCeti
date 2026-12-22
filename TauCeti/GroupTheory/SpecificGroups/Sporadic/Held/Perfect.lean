/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.IsPerfect
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Held.Basic
import TauCeti.Algebra.Group.Subgroup.Closure

/-!
# Perfectness of the Held permutation model

The permutation model `TauCeti.Sporadic.He` on `2058` points is perfect. Its two generators `a`
and `b` and their product have the pairwise coprime orders `2`, `7` and `17`
(`TauCeti.Sporadic.He.orderOf_a`, `TauCeti.Sporadic.He.orderOf_b` and
`TauCeti.Sporadic.He.orderOf_a_mul_b`), so in the abelianization both generators are trivial
(`TauCeti.isPerfect_of_coprime_pow_eq_one`).

This concerns the permutation model. It uses neither the abstract presented group of `He` nor
the order of the model.

## Main results

* `TauCeti.Sporadic.isPerfect_He`: the degree-2058 permutation model is perfect.
-/

public section

namespace TauCeti.Sporadic

/-- The permutation model of the Held group on `2058` points is perfect. -/
instance isPerfect_He : Group.IsPerfect He :=
  isPerfect_of_coprime_pow_eq_one (a := 2) (b := 7) (c := 17)
    (Subgroup.closure_pair_eq_top_of_eq_closure He.a_mem He.b_mem He_def)
    (orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_mk, He.orderOf_a]))
    (orderOf_dvd_iff_pow_eq_one.mp (by rw [Subgroup.orderOf_mk, He.orderOf_b]))
    (orderOf_dvd_iff_pow_eq_one.mp
      (by rw [MulMemClass.mk_mul_mk, Subgroup.orderOf_mk, He.orderOf_a_mul_b]))
    (by norm_num) (by norm_num) (by norm_num)

end TauCeti.Sporadic
