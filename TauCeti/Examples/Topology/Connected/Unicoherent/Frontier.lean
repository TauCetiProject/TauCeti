/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.Topology.Connected.Unicoherent.Frontier
import TauCeti.Topology.Connected.Unicoherent.SimplyConnected

/-!
# Examples: frontiers of components of complements in the plane and on the circle

In a unicoherent space, the components of the complement of a connected set have connected frontiers
(`IsConnected.frontier_connectedComponentIn_compl`).

* In the plane, the complement of a closed disc has one component, and its frontier is a circle,
  which is connected.
* On the circle, the complement of a closed arc with distinct end points is connected, and its
  frontier consists of the two end points. So unicoherence cannot be dropped from the theorem.
-/

open Metric Set TauCeti

-- The complement of a closed disc has only one component, whose frontier is the bounding circle.
example {c z : ℂ} {r : ℝ} (hz : z ∉ closedBall c r) :
    connectedComponentIn (closedBall c r)ᶜ z = (closedBall c r)ᶜ ∧
      frontier (connectedComponentIn (closedBall c r)ᶜ z) = sphere c r := by
  have h : connectedComponentIn (closedBall c r)ᶜ z = (closedBall c r)ᶜ :=
    (isPreconnected_compl_closedBall Complex.one_lt_rank_real_complex c r).connectedComponentIn hz
  exact ⟨h, by rw [h, frontier_compl, frontier_closedBall']⟩

-- Since the plane is unicoherent, this frontier is connected.
example {c z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : z ∉ closedBall c r) :
    IsConnected (frontier (connectedComponentIn (closedBall c r)ᶜ z)) :=
  ((convex_closedBall c r).isConnected
    (nonempty_closedBall.2 hr)).frontier_connectedComponentIn_compl hz

-- On the circle, the complement of a closed arc with distinct end points has only one component,
-- whose frontier consists of the two end points and is not connected.
example {x y z : Circle} (h : x ≠ y) (hz : z ∉ range (Circle.path x y)) :
    IsConnected (range (Circle.path x y)) ∧
      connectedComponentIn (range (Circle.path x y))ᶜ z = (range (Circle.path x y))ᶜ ∧
      frontier (connectedComponentIn (range (Circle.path x y))ᶜ z) = {x, y} ∧
      ¬ IsPreconnected (frontier (connectedComponentIn (range (Circle.path x y))ᶜ z)) := by
  -- The complement is an open arc, so it is connected.
  have hc : connectedComponentIn (range (Circle.path x y))ᶜ z = (range (Circle.path x y))ᶜ := by
    refine IsPreconnected.connectedComponentIn ?_ hz
    rw [Circle.compl_range_path h]
    exact isPreconnected_Ioo.image _ (Circle.path y x).continuous.continuousOn
  -- Its closure is a closed arc, which contains two more points.
  have hcl : closure (range (Circle.path x y))ᶜ = {y, x} ∪ (range (Circle.path x y))ᶜ := by
    rw [Circle.compl_range_path h, ← image_closure_of_isCompact isClosed_closure.isCompact
      (Circle.path y x).continuous.continuousOn, closure_Ioo zero_ne_one,
      ← Ioo_union_both zero_le_one, image_union, image_pair, Path.source, Path.target, union_comm]
  have hends : ({y, x} : Set Circle) ⊆ range (Circle.path x y) :=
    pair_subset ⟨1, (Circle.path x y).target⟩ ⟨0, (Circle.path x y).source⟩
  have hfr : frontier (connectedComponentIn (range (Circle.path x y))ᶜ z) = {x, y} := by
    rw [hc, (isCompact_range (Circle.path x y).continuous).isClosed.isOpen_compl.frontier_eq, hcl,
      union_sdiff_right, sdiff_eq_left.2 (disjoint_compl_right_iff_subset.2 hends), pair_comm]
  refine ⟨isConnected_range (Circle.path x y).continuous, hc, hfr, fun hp ↦ ?_⟩
  rw [hfr] at hp
  exact hp.infinite_of_nontrivial (nontrivial_pair h) (toFinite _)
