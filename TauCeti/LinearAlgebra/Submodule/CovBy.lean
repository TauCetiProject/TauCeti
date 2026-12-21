/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Cover
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.ModularLattice

/-!
# Covering pairs of submodules

If a submodule `W` covers `H` (`H ⋖ W`) in the lattice of submodules of a module `V` over a ring
`R`, then modularity implies that every submodule `U ≤ W` containing a vector `v ∉ H` is spanned
by `U ⊓ H` and `v`.

Over a division ring `K`, this implies that `U ⊓ H` has codimension one in every `U ≤ W` not
contained in `H`, and for any `v ∈ W \ H` the map `U ↦ U ⊓ H` gives a bijection between
`{U : Submodule K V // v ∈ U ∧ U ≤ W}` and `{U : Submodule K V // U ≤ H}` with inverse
`U ↦ U ⊔ K ∙ v`, inducing the corresponding reindexing identity for sums over subspaces.

## Main definitions

* `Submodule.equivLeOfCovBy`: for `H ⋖ W` and `v ∈ W \ H`, the equivalence
  `{U : Submodule K V // v ∈ U ∧ U ≤ W} ≃ {U : Submodule K V // U ≤ H}` sending `U ↦ U ⊓ H`.

## Main results

* `Submodule.inf_sup_span_singleton_of_covBy`: if `H ⋖ W`, `U ≤ W`, `v ∈ U`, and `v ∉ H`, then
  `U ⊓ H ⊔ R ∙ v = U`.
* `Submodule.finrank_eq_finrank_inf_add_one_of_covBy`: if `H ⋖ W`, `U ≤ W`, and `¬U ≤ H`, then
  `Module.finrank K U = Module.finrank K ↥(U ⊓ H) + 1`.
* `Submodule.sum_inf_eq_sum_of_covBy`: reindexing a sum over subspaces `U ≤ W` containing `v` to
  a sum over subspaces `U ≤ H`.
-/

public section

namespace Submodule

/-- If `W` covers `H` in the lattice of submodules over a ring `R`, then any submodule `U ≤ W`
containing a vector `v ∉ H` is spanned by `U ⊓ H` and `v`.

Adapted from `New.inf_sup_span_singleton_of_covBy` in `grh/src/Lib/General/Combinatorics.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem inf_sup_span_singleton_of_covBy {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {H W U : Submodule R V} (hHW : H ⋖ W) (hU : U ≤ W) {v : V} (hv : v ∈ U) (hvH : v ∉ H) :
    U ⊓ H ⊔ R ∙ v = U := by
  have hspan : R ∙ v ≤ U := by simpa
  have hlt : H < H ⊔ R ∙ v := left_lt_sup.mpr (by simpa)
  have hsup : H ⊔ R ∙ v = W :=
    (hHW.eq_or_eq hlt.le (sup_le hHW.le (hspan.trans hU))).resolve_left hlt.ne'
  rw [inf_sup_assoc_of_le _ hspan, hsup, inf_of_le_left hU]

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- If `W` covers `H` in the lattice of subspaces over a division ring `K`, then `U ⊓ H` has
codimension one in every subspace `U ≤ W` that is not contained in `H`.

Adapted from `New.finrank_eq_finrank_inf_add_one_of_covBy` in
`grh/src/Lib/General/Combinatorics.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem finrank_eq_finrank_inf_add_one_of_covBy {H W U : Submodule K V} [Module.Finite K U]
    (hHW : H ⋖ W) (hU : U ≤ W) (hUH : ¬U ≤ H) :
    Module.finrank K U = Module.finrank K ↥(U ⊓ H) + 1 := by
  obtain ⟨v, hv, hvH⟩ : ∃ v ∈ U, v ∉ H := Set.not_subset.mp hUH
  have hv0 : v ≠ 0 := fun h ↦ hvH (h ▸ H.zero_mem)
  have hvUH : v ∉ U ⊓ H := fun h ↦ hvH h.right
  have : Module.Finite K ↥(U ⊓ H) :=
    Module.Finite.of_injective (inclusion (inf_le_left : U ⊓ H ≤ U))
      (inclusion_injective _)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ H) (K ∙ v)
  rw [inf_sup_span_singleton_of_covBy hHW hU hv hvH,
    (disjoint_span_singleton_of_notMem hvUH).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hv0] at h
  exact h

/-- If `W` covers `H` and `v ∈ W \ H`, then `U ↦ U ⊓ H` is a bijection from the subspaces `U ≤ W`
containing `v` onto the subspaces of `H`, with inverse `U ↦ U ⊔ K ∙ v`. -/
def equivLeOfCovBy {H W : Submodule K V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W) (hvH : v ∉ H) :
    {U : Submodule K V // v ∈ U ∧ U ≤ W} ≃ {U : Submodule K V // U ≤ H} where
  toFun U := ⟨U.val ⊓ H, inf_le_right⟩
  invFun U := ⟨U.val ⊔ K ∙ v, mem_sup_right (mem_span_singleton_self v),
    sup_le (U.property.trans hHW.le) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))⟩
  left_inv U := Subtype.ext (inf_sup_span_singleton_of_covBy hHW U.property.right
    U.property.left hvH)
  right_inv U := Subtype.ext <| by
    dsimp only
    have hdisj : Disjoint (K ∙ v) H := (disjoint_span_singleton_of_notMem hvH).symm
    rw [sup_inf_assoc_of_le _ U.property, hdisj.eq_bot, sup_bot_eq]

@[simp]
theorem equivLeOfCovBy_apply {H W : Submodule K V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W)
    (hvH : v ∉ H) (U : {U : Submodule K V // v ∈ U ∧ U ≤ W}) :
    (equivLeOfCovBy hHW hvW hvH U).val = U.val ⊓ H := by
  simp [equivLeOfCovBy]

@[simp]
theorem equivLeOfCovBy_symm_apply {H W : Submodule K V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W)
    (hvH : v ∉ H) (U : {U : Submodule K V // U ≤ H}) :
    ((equivLeOfCovBy hHW hvW hvH).symm U).val = U.val ⊔ K ∙ v := by
  simp [equivLeOfCovBy]

/-- If `W` covers `H` and `v ∈ W \ H`, summing `f (U ⊓ H)` over the subspaces `U ≤ W` containing
`v` equals summing `f U` over the subspaces `U ≤ H`.

Adapted from `New.sum_inf_eq_sum_of_covBy` in `grh/src/Lib/General/Combinatorics.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem sum_inf_eq_sum_of_covBy {M : Type*} [AddCommMonoid M] [Fintype (Submodule K V)]
    {H W : Submodule K V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W) (hvH : v ∉ H)
    [DecidablePred fun U : Submodule K V ↦ v ∈ U ∧ U ≤ W]
    [DecidablePred fun U : Submodule K V ↦ U ≤ H]
    (f : Submodule K V → M) :
    ∑ U : Submodule K V with v ∈ U ∧ U ≤ W, f (U ⊓ H) =
      ∑ U : Submodule K V with U ≤ H, f U := by
  refine Finset.sum_nbij' (fun U ↦ U ⊓ H) (fun U ↦ U ⊔ K ∙ v) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro U _
    simp
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    exact ⟨mem_sup_right (mem_span_singleton_self v),
      sup_le (hU.trans hHW.le) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))⟩
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact inf_sup_span_singleton_of_covBy hHW hU.right hU.left hvH
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have hdisj : Disjoint (K ∙ v) H := (disjoint_span_singleton_of_notMem hvH).symm
    rw [sup_inf_assoc_of_le _ hU, hdisj.eq_bot, sup_bot_eq]

end DivisionRing

end Submodule
