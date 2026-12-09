/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable

/-!
# Commensurability and intersection with a fixed subgroup

Intersecting two commensurable subgroups `H` and `K` of `G` with a third subgroup `L` gives
commensurable subgroups `L ⊓ H` and `L ⊓ K`. Consequently an element of `L` that commensurates `H`
also commensurates `L ⊓ H`: conjugation by it preserves `L`.

This is how a level `K = L ⊓ U` cut out of a group `L` by a subgroup `U` of an ambient group is seen
to be commensurated by `L` once `U` is commensurated by the ambient group, for instance when `U` is
a compact open subgroup of a topological group and `L` is an arbitrary subgroup.

## Main results

* `Subgroup.Commensurable.inf_left_inf`: `L ⊓ H` and `L ⊓ K` are commensurable if `H` and `K` are.
* `Subgroup.Commensurable.inf_commensurator_le`: `L ⊓ commensurator H ≤ commensurator (L ⊓ H)`.
-/

public section

open scoped Pointwise

namespace Subgroup.Commensurable

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- **Commensurability survives intersection with a subgroup**: if `H` and `K` are commensurable,
then so are `L ⊓ H` and `L ⊓ K`. -/
theorem inf_left_inf (h : Commensurable H K) (L : Subgroup G) :
    Commensurable (L ⊓ H) (L ⊓ K) := by
  have key {A B : Subgroup G} (hAB : A.IsFiniteRelIndex B) : (L ⊓ A).IsFiniteRelIndex (L ⊓ B) :=
    .inf (isFiniteRelIndex_iff_relIndex_ne_zero.mpr
      (by rw [relIndex_eq_one.mpr inf_le_left]; exact one_ne_zero))
      (isFiniteRelIndex_of_le_right A inf_le_right)
  exact ⟨key h.1, key h.2⟩

/-- **The commensurator of an intersection**: an element of `L` that commensurates `H` also
commensurates `L ⊓ H`. -/
theorem inf_commensurator_le (L H : Subgroup G) :
    L ⊓ commensurator H ≤ commensurator (L ⊓ H) := by
  rintro g ⟨hgL, hgH⟩
  rw [commensurator_mem_iff, smul_inf, conj_smul_eq_self_of_mem hgL]
  exact inf_left_inf hgH L

end Subgroup.Commensurable
