/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentSize
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The size of a largest connected component

For a graph `G` on a finite vertex type, `G.maxComponentSize` is the number of vertices of a
largest connected component of `G`, the maximum of `G.componentSize v` over the vertices `v`. It
is `0` when there are no vertices. This is the quantity whose growth describes the phase transition
of the binomial random graph.

## Main definitions

* `SimpleGraph.maxComponentSize`: the number of vertices of a largest connected component.

## Main results

* `SimpleGraph.maxComponentSize_le_iff`, `SimpleGraph.lt_maxComponentSize_iff`: comparing the
  largest component size with a number means comparing the component sizes of the vertices with it.
* `SimpleGraph.le_maxComponentSize_iff`: for positive `t`, the largest component has at least `t`
  vertices exactly when some component does.
* `SimpleGraph.exists_componentSize_eq_maxComponentSize`: some vertex lies in a largest component.
* `SimpleGraph.maxComponentSize_mono`: adding edges can only enlarge the largest component.
* `SimpleGraph.maxComponentSize_pos_iff`, `SimpleGraph.maxComponentSize_le_card`: the largest
  component size lies between `1` and the number of vertices when there is a vertex.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The number of vertices of a largest connected component of a graph on a finite vertex type;
it is `0` when there are no vertices. -/
noncomputable def maxComponentSize : ℕ :=
  univ.sup G.componentSize

theorem maxComponentSize_def : G.maxComponentSize = univ.sup G.componentSize :=
  (rfl)

theorem componentSize_le_maxComponentSize (v : V) : G.componentSize v ≤ G.maxComponentSize :=
  le_sup (mem_univ v)

variable {G}

/-- The largest component has at most `t` vertices exactly when every component does. -/
theorem maxComponentSize_le_iff {t : ℕ} :
    G.maxComponentSize ≤ t ↔ ∀ v, G.componentSize v ≤ t := by
  simp [maxComponentSize]

/-- The largest component has more than `t` vertices exactly when some component does. -/
theorem lt_maxComponentSize_iff {t : ℕ} :
    t < G.maxComponentSize ↔ ∃ v, t < G.componentSize v := by
  simp [maxComponentSize, Finset.lt_sup_iff]

/-- For positive `t`, the largest component has at least `t` vertices exactly when some component
does. -/
theorem le_maxComponentSize_iff {t : ℕ} (ht : 0 < t) :
    t ≤ G.maxComponentSize ↔ ∃ v, t ≤ G.componentSize v := by
  simp [maxComponentSize, Finset.le_sup_iff ht]

/-- Adding edges can only enlarge the largest component. -/
theorem maxComponentSize_mono {H : SimpleGraph V} (h : G ≤ H) :
    G.maxComponentSize ≤ H.maxComponentSize :=
  maxComponentSize_le_iff.2 fun v ↦
    (componentSize_mono h v).trans (H.componentSize_le_maxComponentSize v)

variable (G)

/-- Some vertex lies in a component of the largest size. -/
theorem exists_componentSize_eq_maxComponentSize [Nonempty V] :
    ∃ v, G.componentSize v = G.maxComponentSize := by
  obtain ⟨v, -, hv⟩ := exists_mem_eq_sup univ univ_nonempty G.componentSize
  exact ⟨v, hv.symm⟩

/-- The largest component has a vertex exactly when the graph has one. -/
@[simp]
theorem maxComponentSize_pos_iff : 0 < G.maxComponentSize ↔ Nonempty V := by
  simp [lt_maxComponentSize_iff]

/-- A graph without vertices has largest component size `0`. -/
@[simp]
theorem maxComponentSize_of_isEmpty [IsEmpty V] : G.maxComponentSize = 0 := by
  simp [maxComponentSize]

theorem maxComponentSize_le_card : G.maxComponentSize ≤ Fintype.card V :=
  maxComponentSize_le_iff.2 fun v ↦ componentSize_le_card (mem_univ v) fun _ _ _ _ ↦ mem_univ _

end SimpleGraph
