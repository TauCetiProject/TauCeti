/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum

/-!
# The average of a normal subgroup is central

Let `N` be a finite normal subgroup of a group `G`. The normalized sum `e_N` of `N`
(`TauCeti.groupAlgebraSubgroupAverage`), which is `|N|⁻¹ ∑_{n ∈ N} n` if `|N|` is a unit of `R` and
`0` otherwise, is a central idempotent of `R[G]`. This file records it as an element of the centre
and describes the elements below it.

## Main definitions

* `TauCeti.centerGroupAlgebraSubgroupAverage`: `e_N` as an element of the centre of `R[G]`.

## Main results

* `TauCeti.groupAlgebraSubgroupAverage_mem_center`: `e_N` is central.
* `TauCeti.single_mul_eq_self_of_mul_groupAlgebraSubgroupAverage_eq_self`: `N` fixes the elements
  `b` with `b e_N = b` under left multiplication.
-/

public section

open MonoidAlgebra

namespace TauCeti

variable {G : Type*} [Group G] {N : Subgroup G} [Fintype N] (R : Type*) [CommSemiring R]

/-- The average of a finite normal subgroup is central in the group algebra. -/
theorem groupAlgebraSubgroupAverage_mem_center (N : Subgroup G) [Fintype N] [N.Normal] :
    groupAlgebraSubgroupAverage R N ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  classical
  refine Subalgebra.mem_center_iff.2 fun x ↦ ?_
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    ext h
    simp only [of_apply, coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
      groupAlgebraSubgroupAverage_coeff, (inferInstance : N.Normal).mem_comm_iff (a := g⁻¹)]
  | add x y hx hy => rw [add_mul, hx, hy, mul_add]
  | smul r x hx => rw [smul_mul_assoc, hx, mul_smul_comm]

/-- The average of a finite normal subgroup, as an element of the centre of the group algebra. -/
noncomputable def centerGroupAlgebraSubgroupAverage (N : Subgroup G) [Fintype N] [N.Normal] :
    Subalgebra.center R (MonoidAlgebra R G) :=
  ⟨groupAlgebraSubgroupAverage R N, groupAlgebraSubgroupAverage_mem_center R N⟩

/-- `TauCeti.centerGroupAlgebraSubgroupAverage` is the average, read in the group algebra. -/
@[simp]
theorem coe_centerGroupAlgebraSubgroupAverage (N : Subgroup G) [Fintype N] [N.Normal] :
    (centerGroupAlgebraSubgroupAverage R N : MonoidAlgebra R G) =
      groupAlgebraSubgroupAverage R N :=
  (rfl)

/-- The central average of a finite normal subgroup is idempotent. -/
theorem isIdempotentElem_centerGroupAlgebraSubgroupAverage (N : Subgroup G) [Fintype N]
    [N.Normal] : IsIdempotentElem (centerGroupAlgebraSubgroupAverage R N) :=
  Subtype.ext (isIdempotentElem_groupAlgebraSubgroupAverage R N).eq

variable {R}

/-- An element `b` with `b e_N = b` is fixed by left multiplication by `N`. -/
theorem single_mul_eq_self_of_mul_groupAlgebraSubgroupAverage_eq_self [N.Normal]
    {b : MonoidAlgebra R G} (hb : b * groupAlgebraSubgroupAverage R N = b) {n : G} (hn : n ∈ N) :
    single n 1 * b = b := by
  have hc := Subalgebra.mem_center_iff.1 (groupAlgebraSubgroupAverage_mem_center R N) b
  rw [← hb, hc, ← mul_assoc, single_mul_groupAlgebraSubgroupAverage R N ⟨n, hn⟩]

/-- A central element lies below the central average exactly when it lies below the average in the
group algebra. -/
theorem mul_centerGroupAlgebraSubgroupAverage_eq_self_iff [N.Normal]
    {x : Subalgebra.center R (MonoidAlgebra R G)} :
    x * centerGroupAlgebraSubgroupAverage R N = x ↔
      (x : MonoidAlgebra R G) * groupAlgebraSubgroupAverage R N = x := by
  rw [Subtype.ext_iff, MulMemClass.coe_mul, coe_centerGroupAlgebraSubgroupAverage]

end TauCeti
