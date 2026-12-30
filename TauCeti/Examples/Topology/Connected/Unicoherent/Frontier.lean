/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Connected.Unicoherent.Frontier
import TauCeti.Topology.Connected.Unicoherent.SimplyConnected
import TauCeti.Topology.Path.Arc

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
  (isConnected_closedBall hr).frontier_connectedComponentIn_compl hz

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
    exact (Circle.isPathConnected_path_image_Ioo y x).isConnected.isPreconnected
  -- Its closure is the opposite closed arc, which meets the first one in the two end points.
  have hfr : frontier (connectedComponentIn (range (Circle.path x y))ᶜ z) = {x, y} := by
    rw [hc, frontier_compl, frontier_eq_closure_inter_closure,
      (isCompact_range (Circle.path x y).continuous).isClosed.closure_eq, Circle.compl_range_path h,
      Path.closure_image_Ioo, Circle.range_path_inter_range_path h]
  refine ⟨isConnected_range (Circle.path x y).continuous, hc, hfr, fun hp ↦ ?_⟩
  rw [hfr] at hp
  exact hp.infinite_of_nontrivial (nontrivial_pair h) (toFinite _)
