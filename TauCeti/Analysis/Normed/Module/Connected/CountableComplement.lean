/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Bounded sets that are open and closed off a countable set

In a real normed space `E` of dimension greater than one the complement of a countable set `F` is
connected and dense, and it is not contained in a compact set. So a subset of a compact set which is
open and closed at every point outside a closed countable set `F` is contained in `F`
(`Set.Countable.subset_of_forall_mem_nhds_of_forall_mem_closure`). This is an identity principle for
sets, used to show that a set of bad points which propagates away from finitely many exceptional
points is contained in the exceptional ones.

## Main results

* `Set.Countable.subset_of_forall_mem_nhds_of_forall_mem_closure`: a subset of a compact set which
  is open and closed off a closed countable set `F` is contained in `F`.
-/

public section

open Set Topology

/-- In a real normed space of dimension greater than one, let `F` be a closed countable set and `D`
a subset of a compact set. If `D` is open and closed off `F`, that is, `D` is a neighbourhood of
each of its points outside `F` and contains each point of its closure outside `F`, then
`D ⊆ F`. -/
theorem Set.Countable.subset_of_forall_mem_nhds_of_forall_mem_closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E) {D F K : Set E}
    (hF : F.Countable) (hFc : IsClosed F) (hK : IsCompact K) (hDK : D ⊆ K)
    (hopen : ∀ x ∈ D, x ∉ F → D ∈ 𝓝 x) (hclosed : ∀ x ∈ closure D, x ∉ F → x ∈ D) : D ⊆ F := by
  by_contra h
  obtain ⟨x₀, h₀, h₀F⟩ := not_subset.1 h
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  have : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  -- The complement of `F` is connected, so it lies in `D`, and hence in `K`.
  have hsub : Fᶜ ⊆ D \ F :=
    (hF.isConnected_compl_of_one_lt_rank hE).isPreconnected.subset_of_closure_inter_subset
      (isOpen_iff_mem_nhds.2 fun x hx ↦ Filter.inter_mem (hopen x hx.1 hx.2)
        (hFc.isOpen_compl.mem_nhds hx.2))
      ⟨x₀, h₀F, h₀, h₀F⟩ fun x hx ↦ ⟨hclosed x (closure_mono sdiff_subset hx.1) hx.2, hx.2⟩
  -- As it is dense, `K` is the whole space.
  refine noncompact_univ E ?_
  rwa [← ((hF.dense_compl ℝ).mono fun x hx ↦ hDK (hsub hx).1).closure_eq,
    hK.isClosed.closure_eq]
