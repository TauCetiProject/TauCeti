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
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Order.ModularLattice.CovBy

/-!
# Covering pairs of submodules

If a submodule `W` covers `H` (`H ⋖ W`) in the lattice of submodules of a module `V` over a ring
`R`, then modularity implies that every submodule `U ≤ W` containing a vector `v ∉ H` is spanned
by `U ⊓ H` and `v`.

Over a division ring `K`, this implies that `U ⊓ H` has codimension one in every
finite-dimensional `U ≤ W` not contained in `H`, and for any `v ∈ W \ H` the map `U ↦ U ⊓ H` gives
an order isomorphism from `{U : Submodule K V // v ∈ U ∧ U ≤ W}` to `{U : Submodule K V // U ≤ H}`
with inverse `U ↦ U ⊔ K ∙ v`. The isomorphism needs no finiteness. When `V` has only finitely many
subspaces (`[Fintype (Submodule K V)]`), it induces the corresponding reindexing identity for sums
over subspaces.

## Main definitions

* `CovBy.orderIsoLe`: for `H ⋖ W` and `v ∈ W \ H`, the order isomorphism
  `{U : Submodule K V // v ∈ U ∧ U ≤ W} ≃o {U : Submodule K V // U ≤ H}` sending `U ↦ U ⊓ H`.

## Main results

* `CovBy.inf_sup_span_singleton`: if `H ⋖ W`, `U ≤ W`, `v ∈ U`, and `v ∉ H`, then
  `U ⊓ H ⊔ R ∙ v = U`.
* `CovBy.finrank_eq_finrank_inf_add_one`: if `H ⋖ W`, `U ≤ W` is finite-dimensional, and
  `¬U ≤ H`, then `Module.finrank K U = Module.finrank K ↥(U ⊓ H) + 1`.
* `Submodule.covBy_iff_finrank_eq_add_one`: a finite-dimensional subspace `W` covers `U` exactly
  when `U ≤ W` and `Module.finrank K W = Module.finrank K U + 1`.
* `CovBy.sum_inf_eq_sum`: if `V` has only finitely many subspaces, reindexing a sum over subspaces
  `U ≤ W` containing `v` to a sum over subspaces `U ≤ H`.
-/

public section

namespace CovBy

/-- If `W` covers `H` in the lattice of submodules over a ring `R`, then any submodule `U ≤ W`
containing a vector `v ∉ H` is spanned by `U ⊓ H` and `v`.

Adapted from `New.inf_sup_span_singleton_of_covBy` in `grh/src/Lib/General/Combinatorics.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem inf_sup_span_singleton {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {H W U : Submodule R V} (hHW : H ⋖ W) (hU : U ≤ W) {v : V} (hv : v ∈ U) (hvH : v ∉ H) :
    U ⊓ H ⊔ R ∙ v = U :=
  hHW.inf_sup_eq hU (by simpa) (by simpa)

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- If `W` covers `H` in the lattice of subspaces over a division ring `K`, then `U ⊓ H` has
codimension one in every finite-dimensional subspace `U ≤ W` that is not contained in `H`.

Adapted from `New.finrank_eq_finrank_inf_add_one_of_covBy` in
`grh/src/Lib/General/Combinatorics.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem finrank_eq_finrank_inf_add_one {H W U : Submodule K V} [Module.Finite K U]
    (hHW : H ⋖ W) (hU : U ≤ W) (hUH : ¬U ≤ H) :
    Module.finrank K U = Module.finrank K ↥(U ⊓ H) + 1 := by
  obtain ⟨v, hv, hvH⟩ : ∃ v ∈ U, v ∉ H := Set.not_subset.mp hUH
  rw [← TauCeti.finrank_sup_span_singleton_eq_add_one fun h : v ∈ U ⊓ H ↦ hvH h.right,
    hHW.inf_sup_span_singleton hU hv hvH]

/-- If `W` covers `H` and `v ∈ W \ H`, then `U ↦ U ⊓ H` is an order isomorphism from the subspaces
`U ≤ W` containing `v` onto the subspaces of `H`, with inverse `U ↦ U ⊔ K ∙ v`. -/
def orderIsoLe {H W : Submodule K V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W) (hvH : v ∉ H) :
    {U : Submodule K V // v ∈ U ∧ U ≤ W} ≃o {U : Submodule K V // U ≤ H} :=
  have hinf : H ⊓ K ∙ v = ⊥ := (Submodule.disjoint_span_singleton_of_notMem hvH).eq_bot
  have hsup : H ⊔ K ∙ v = W := by
    simpa [inf_eq_right.mpr hHW.le] using hHW.inf_sup_span_singleton le_rfl hvW hvH
  (Subtype.orderIso fun U ↦ by simp [hsup]).trans <|
    (infIccOrderIsoIccSup H (K ∙ v)).symm.trans <|
      Subtype.orderIso fun U ↦ by simp [hinf]

@[simp]
theorem orderIsoLe_apply {H W : Submodule K V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W)
    (hvH : v ∉ H) (U : {U : Submodule K V // v ∈ U ∧ U ≤ W}) :
    (orderIsoLe hHW hvW hvH U).val = U.val ⊓ H := by
  simp [orderIsoLe, OrderIso.symm, inf_comm]

@[simp]
theorem orderIsoLe_symm_apply {H W : Submodule K V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W)
    (hvH : v ∉ H) (U : {U : Submodule K V // U ≤ H}) :
    ((orderIsoLe hHW hvW hvH).symm U).val = U.val ⊔ K ∙ v := by
  have hU := ((orderIsoLe hHW hvW hvH).symm U).property
  simpa [← orderIsoLe_apply hHW hvW hvH] using
    (hHW.inf_sup_span_singleton hU.right hU.left hvH).symm

/-- If `V` has only finitely many subspaces, `W` covers `H` and `v ∈ W \ H`, then summing
`f (U ⊓ H)` over the subspaces `U ≤ W` containing `v` equals summing `f U` over the subspaces
`U ≤ H`.

Adapted from `New.sum_inf_eq_sum_of_covBy` in `grh/src/Lib/General/Combinatorics.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem sum_inf_eq_sum {M : Type*} [AddCommMonoid M] [Fintype (Submodule K V)]
    {H W : Submodule K V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W) (hvH : v ∉ H)
    [DecidablePred fun U : Submodule K V ↦ v ∈ U ∧ U ≤ W]
    [DecidablePred fun U : Submodule K V ↦ U ≤ H]
    (f : Submodule K V → M) :
    ∑ U : Submodule K V with v ∈ U ∧ U ≤ W, f (U ⊓ H) =
      ∑ U : Submodule K V with U ≤ H, f U := by
  rw [Finset.sum_subtype _ fun U ↦ Finset.mem_filter_univ U,
    Finset.sum_subtype _ fun U ↦ Finset.mem_filter_univ U]
  exact Fintype.sum_equiv (hHW.orderIsoLe hvW hvH).toEquiv _ _ fun U ↦ by simp

end DivisionRing

end CovBy

/-- A finite-dimensional subspace `W` covers a subspace `U` exactly when it contains `U` and its
dimension is larger by one. -/
theorem Submodule.covBy_iff_finrank_eq_add_one {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {U W : Submodule K V} [Module.Finite K W] :
    U ⋖ W ↔ U ≤ W ∧ Module.finrank K W = Module.finrank K U + 1 := by
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨hle, hdim⟩ ↦ ⟨lt_of_le_of_ne hle ?_, fun T hUT hTW ↦ ?_⟩⟩
  · rw [h.finrank_eq_finrank_inf_add_one le_rfl h.lt.not_ge, inf_eq_right.mpr h.le]
  · rintro rfl
    omega
  · have : Module.Finite K T := Submodule.finiteDimensional_of_le hTW.le
    have := Submodule.finrank_lt_finrank_of_lt hUT
    have := Submodule.finrank_lt_finrank_of_lt hTW
    omega
