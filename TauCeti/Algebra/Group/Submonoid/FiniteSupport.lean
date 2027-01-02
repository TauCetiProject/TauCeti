/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Submonoid.Finite

/-!
# Families with finite support in a submonoid of a product

Mathlib's `Submonoid.pi_mem_of_mulSingle_mem` says that a submonoid of a product of monoids over a
finite index type contains a family as soon as it contains its components. This file records the
version for an arbitrary index type and a family with finite support. It applies to subgroups as
well.

## Main results

* `Submonoid.pi_mem_of_mulSingle_mem_of_finite`, `AddSubmonoid.pi_mem_of_single_mem_of_finite`:
  a submonoid of a product contains a family with finite support if it contains its nontrivial
  components.
-/

public section

/-- A submonoid, or a subgroup, of a product contains a family with finite support as soon as it
contains its nontrivial components. The index type can be infinite. -/
@[to_additive /-- An additive submonoid, or an additive subgroup, of a product contains a family
with finite support as soon as it contains its nonzero components. The index type can be
infinite. -/]
theorem Submonoid.pi_mem_of_mulSingle_mem_of_finite {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, MulOneClass (M i)] {S : Type*} [SetLike S (∀ i, M i)] [SubmonoidClass S (∀ i, M i)]
    {H : S} {x : ∀ i, M i} (hx : {i | x i ≠ 1}.Finite)
    (h : ∀ i, x i ≠ 1 → Pi.mulSingle i (x i) ∈ H) : x ∈ H :=
  Submonoid.pi_mem_of_mulSingle_mem_aux hx.toFinset x (by simp) (by simpa using h)
