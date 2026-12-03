/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TauCeti.Order.Filter.TendstoCofinite

/-!
# Unweighted traces along finite maps

Mathlib's `Filter.TendstoCofinite.mapDomain` sums a function over the fibres of a
map with finite fibres. The identities `Filter.TendstoCofinite.mapDomain_id` and
`Filter.TendstoCofinite.mapDomain_comp` describe its functoriality. The lemma
`Filter.TendstoCofinite.sum_mul_mapDomain` identifies it as adjoint to pullback
for the finite-sum pairing. This is the unweighted part of the trace between
levels; no arithmetic stabilizer multiplicities are included.
-/

public section

open Finset

namespace Filter.TendstoCofinite

variable {α β R : Type*}

/-- For the finite-sum pairing, pulling back `f` along `π` is adjoint to tracing `g`
along `π` with `mapDomain`. -/
theorem sum_mul_mapDomain [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (π : α → β) (f : β → R) (g : α → R) :
    ∑ a, f (π a) * g a = ∑ b, f b * mapDomain π g b := by
  classical
  calc
    (∑ a, f (π a) * g a) = ∑ b, ∑ a ∈ univ with π a = b, f (π a) * g a :=
      (sum_fiberwise univ π _).symm
    _ = ∑ b, ∑ a ∈ univ with π a = b, f b * g a :=
      sum_congr rfl fun b _ ↦ sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]
    _ = ∑ b, f b * mapDomain π g b :=
      sum_congr rfl fun b _ ↦ by
        rw [mapDomain, mul_sum, univ_filter_eq_toFinset_preimage_singleton]

end Filter.TendstoCofinite
