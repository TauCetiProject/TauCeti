/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Simple connectivity of convex sets

Nonempty star-convex subsets of a topological additive commutative monoid equipped with a
continuous `MulActionWithZero` of `ℝ` (in particular, any real topological vector space) are
simply connected. In particular, this applies to nonempty convex subsets.

The straight-line contraction generalizes Mathlib's `StarConvex.contractibleSpace` (which assumes
`AddCommGroup E` and `Module ℝ E`) by requiring only `AddCommMonoid E` and `MulActionWithZero ℝ E`,
matching `Mathlib.Analysis.Convex.Segment`.

## Main declarations

* `StarConvex.isSimplyConnected`: a nonempty star-convex subset is simply connected.
* `Convex.isSimplyConnected`: a nonempty convex subset is simply connected.
-/

public section

variable {E : Type*} [AddCommMonoid E] [MulActionWithZero ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E}

/-- A nonempty star-convex subset of a topological additive commutative monoid with a continuous
`MulActionWithZero` of `ℝ` (in particular, a real topological vector space) is simply connected. -/
protected theorem StarConvex.isSimplyConnected {x : E} (h : StarConvex ℝ x s) (hne : s.Nonempty) :
    IsSimplyConnected s := by
  obtain ⟨y, hy⟩ := hne
  have : ContractibleSpace s := (contractible_iff_id_nullhomotopic s).2
    ⟨⟨x, h.segment_subset hy (left_mem_segment ℝ x y)⟩,
      ⟨⟨⟨fun p ↦ ⟨p.1.val • x + (1 - p.1.val) • (p.2 : E),
          h p.2.property p.1.property.1 (sub_nonneg.2 p.1.property.2) (add_sub_cancel _ _)⟩,
        by fun_prop⟩,
        fun _ ↦ by simp, fun _ ↦ by simp⟩⟩⟩
  exact SimplyConnectedSpace.ofContractible s

/-- A nonempty convex subset of a topological additive commutative monoid with a continuous
`MulActionWithZero` of `ℝ` (in particular, a real topological vector space) is simply connected. -/
protected theorem Convex.isSimplyConnected (hs : Convex ℝ s) (hne : s.Nonempty) :
    IsSimplyConnected s :=
  let ⟨_, hx⟩ := hne
  (hs.starConvex hx).isSimplyConnected hne
