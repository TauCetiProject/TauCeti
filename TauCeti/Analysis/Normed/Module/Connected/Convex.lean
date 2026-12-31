/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Convex sets without a point

A convex set with nonempty interior in a real topological vector space of dimension greater than one
stays connected when a point is removed. The point may lie on the frontier of the set, so this
applies to half-balls and to other models of neighbourhoods of boundary points and corners of a
manifold.

## Main results

* `Convex.isConnected_sdiff_singleton`: a convex set with an interior point, in dimension greater
  than one, is connected when a point is removed.
-/

public section

open Set Topology

/-- Removing a point from a convex set with nonempty interior, in a real topological vector space of
dimension greater than one, leaves a connected set. The point may lie on the frontier of the
set. -/
theorem Convex.isConnected_sdiff_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (h : 1 < Module.rank ℝ E) {s : Set E} (hs : Convex ℝ s) (hint : (interior s).Nonempty) (q : E) :
    IsConnected (s \ {q}) := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans h)
  -- For the interior, translate `q` to `0` and remove the zero subspace.
  have hopen : IsPreconnected (interior s \ {q}) := by
    have h0 := (hs.interior.translate_preimage_right q).isPreconnected_sdiff_of_one_lt_codim
      (isOpen_interior.preimage (continuous_const_add q)) (F := ⊥)
      (by rwa [(Submodule.quotEquivOfEqBot (⊥ : Submodule ℝ E) rfl).rank_eq])
    convert h0.image (q + ·) (continuous_const_add q).continuousOn using 1
    ext x
    simp [image_add_left, eq_comm]
  have hcl : interior s ⊆ closure (interior s \ {q}) :=
    (dense_compl_singleton q).open_subset_closure_inter isOpen_interior
  refine ⟨(closure_nonempty_iff.1 (hint.mono hcl)).mono (sdiff_subset_sdiff_left interior_subset),
    hopen.subset_closure (sdiff_subset_sdiff_left interior_subset) fun x hx ↦ ?_⟩
  exact closure_minimal hcl isClosed_closure
    ((hs.closure_interior_eq_closure_of_nonempty_interior hint).symm ▸ subset_closure hx.1)
