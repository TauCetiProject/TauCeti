/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Combinatorics.Incidence.Basic
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Unit distances as incidences

An ordered pair of points at distance one gives an incidence of the first point with the
unit sphere about the second. When distinct centres give distinct spheres, this counts
each incidence exactly once. This is the reduction used for the planar unit distance
problem in H. Kaplan, J. Matoušek and M. Sharir, *Simple proofs of classical theorems in
discrete geometry via the Guth–Katz polynomial partitioning technique*, arXiv:1102.5391v1, §7.
-/

public section

namespace Finset

open Metric

variable {α : Type*}

section Dist

variable [Dist α]

/-- The ordered pairs of points of `P` at distance one. -/
noncomputable def unitDistancePairs (P : Finset α) : Finset (α × α) :=
  Rel.interedges (fun x y ↦ dist x y = 1) P P

/-- Unit distance pairs are the edges of the distance-one relation on `P`. -/
theorem unitDistancePairs_def (P : Finset α) :
    P.unitDistancePairs = Rel.interedges (fun x y ↦ dist x y = 1) P P := (rfl)

/-- Both endpoints belong to `P` and their distance is one. -/
@[simp, grind =]
theorem mem_unitDistancePairs {P : Finset α} {x : α × α} :
    x ∈ P.unitDistancePairs ↔ x.1 ∈ P ∧ x.2 ∈ P ∧ dist x.1 x.2 = 1 := by
  rw [unitDistancePairs_def, Rel.mem_interedges_iff]

/-- The empty set has no unit distance pairs. -/
@[simp]
theorem unitDistancePairs_empty : (∅ : Finset α).unitDistancePairs = ∅ := by
  rw [unitDistancePairs_def, Rel.interedges_empty_left]

end Dist

/-- A singleton has no unit distance pairs. -/
@[simp]
theorem unitDistancePairs_singleton [PseudoMetricSpace α] (p : α) :
    ({p} : Finset α).unitDistancePairs = ∅ := by
  ext ⟨x, y⟩
  simp +contextual

/-- The number of ordered unit distance pairs equals the number of incidences with the
unit spheres centred at the points, provided these spheres distinguish their centres. -/
theorem card_unitDistancePairs_eq_incidences [PseudoMetricSpace α] [DecidableEq (Set α)]
    (P : Finset α) (h : Set.InjOn (fun c ↦ sphere c 1) (P : Set α)) :
    #P.unitDistancePairs = incidences P (P.image fun c ↦ sphere c 1) := by
  classical
  rw [unitDistancePairs_def, Rel.card_interedges_eq_sum, incidences_eq_sum_points]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [filter_image, card_image_of_injOn (h.mono (filter_subset _ _))]
  simp

end Finset
