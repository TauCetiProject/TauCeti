/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Order.Lattice
public import TauCeti.Combinatorics.SimpleGraph.Maps
public import TauCeti.MeasureTheory.PiSystem

/-!
# Measurability of individual simple graphs and of relabelling

Mathlib equips `SimpleGraph V` with the sigma-algebra induced by all adjacency coordinates. When
`V` is countable, an individual graph is measurable because its edge set is a measurable point in
the countable product space. This supplies the discrete integration API for finite random graphs.

Each adjacency coordinate of a graph pulled back along a map of vertex types is a single
adjacency coordinate of the source graph, so the pullback is measurable with no hypothesis on
either vertex type. This is what lets a random graph be restricted to a window of labels: the
window `SimpleGraph.restrictFin` is the special case along `Fin.val`.

For graphs on `ℕ` the windows carve out the *window cylinders*, the events that a prescribed
finite window occurs. Two cylinders meet in a cylinder, and every adjacency coordinate is read
off a long enough window, so the cylinders are a π-system generating the sigma-algebra. That is
the test family for the two standard reductions on infinite graphs: a finite measure is
determined by its values on cylinders, and a family of probability measures is measurable once
its cylinder masses are.

## Main definitions

* `SimpleGraph.restrictFinCylinders` — the window cylinders of graphs on `ℕ`.

## Main results

* `SimpleGraph.instMeasurableSingletonClass` — singletons of graphs on a countable vertex type are
  measurable;
* `SimpleGraph.measurableSet_Iic` and `SimpleGraph.measurableSet_Ici` — on a countable vertex
  type, the subgraphs of a fixed graph form a measurable set, and so do its supergraphs;
* `SimpleGraph.measurableSet_setOf_isIsolated` — on a countable vertex type, the event that a
  vertex is isolated is measurable;
* `SimpleGraph.instMeasurableSup₂` — the union of two graphs depends measurably on the pair;
* `SimpleGraph.measurable_comap` — pulling back along a map of vertex types is measurable;
* `SimpleGraph.measurable_restrictFin` — taking a window is measurable;
* `SimpleGraph.measurable_compl` — taking the complement is measurable;
* `SimpleGraph.instMeasurableSup₂` and `SimpleGraph.instMeasurableInf₂` — the union and the
  intersection of two graphs depend measurably on the pair;
* `SimpleGraph.measurable_deleteIncidenceSet` — erasing the edges at a vertex is measurable;
* `SimpleGraph.measurable_mem_edgeSet_apply` and `SimpleGraph.measurable_mem_edgeSet` — reading
  the edge indicator of one pair, or of all pairs, is measurable;
* `SimpleGraph.measurable_fromEdgeSet_setOf` — the graph spanned by a family of truth values
  indexed by the pairs depends measurably on the family;
* `SimpleGraph.measurable_decide_le` — on a countable vertex type, the indicators that a graph
  contains each member of a family of graphs depend measurably on the graph;
* `SimpleGraph.isPiSystem_restrictFinCylinders` and
  `SimpleGraph.generateFrom_restrictFinCylinders` — the window cylinders are a π-system
  generating the sigma-algebra on `SimpleGraph ℕ`;
* `SimpleGraph.measure_ext_of_map_restrictFin` — a finite measure on `SimpleGraph ℕ` is
  determined by the laws of its finite windows.

## Reference

* C. Freer, `cameronfreer/graphon` at commit
  `6eccca5bbe5c9df46d7129bf59575b8b9b1d6699`, Apache-2.0, `Graphon/SamplingLaw.lean`. The
  instance is adapted from its measurable singleton instance; the proof here goes through
  Mathlib's `SimpleGraph.measurableEmbedding_edgeSet`.
-/

public section

open MeasureTheory

namespace SimpleGraph

variable {V : Type*}

/-- The canonical measurable space on simple graphs over a countable vertex type has measurable
singletons. -/
instance instMeasurableSingletonClass [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    rw [← measurableEmbedding_edgeSet.measurableSet_image, Set.image_singleton]
    exact MeasurableSet.singleton _

/-- On a countable vertex type, the subgraphs of a fixed graph form a measurable set: a graph lies
below `H` when none of the countably many non-edges of `H` is one of its edges. -/
theorem measurableSet_Iic [Countable V] (H : SimpleGraph V) : MeasurableSet (Set.Iic H) := by
  have : Set.Iic H = {G | ∀ v w, G.Adj v w → H.Adj v w} := by
    ext G
    rw [Set.mem_Iic, le_iff_adj, Set.mem_ofPred_eq]
  rw [this]
  exact measurableSet_setOfPred.2 <| Measurable.forall fun v => .forall fun w =>
    (measurable_iff_adj.1 measurable_id v w).imp measurable_const

/-- On a countable vertex type, the supergraphs of a fixed graph form a measurable set: a graph lies
above `H` when each of the countably many edges of `H` is one of its edges. -/
theorem measurableSet_Ici [Countable V] (H : SimpleGraph V) : MeasurableSet (Set.Ici H) := by
  have : Set.Ici H = {G | ∀ v w, H.Adj v w → G.Adj v w} := by
    ext G
    rw [Set.mem_Ici, le_iff_adj, Set.mem_ofPred_eq]
  rw [this]
  exact measurableSet_setOfPred.2 <| Measurable.forall fun v => .forall fun w =>
    measurable_const.imp (measurable_iff_adj.1 measurable_id v w)

/-- On a countable vertex type, the event that a vertex is isolated is measurable: it is the
intersection over the countably many other vertices of the events that they are not adjacent. -/
theorem measurableSet_setOf_isIsolated [Countable V] (v : V) :
    MeasurableSet {G : SimpleGraph V | G.IsIsolated v} :=
  measurableSet_setOfPred.2 <| Measurable.forall fun w =>
    (measurable_iff_adj.1 measurable_id v w).not

variable {W : Type*}

/-- Pulling a simple graph back along a map of vertex types is measurable: each adjacency
coordinate of the pullback is an adjacency coordinate of the source. -/
@[fun_prop]
theorem measurable_comap (f : V → W) :
    Measurable (SimpleGraph.comap f : SimpleGraph W → SimpleGraph V) :=
  measurable_iff_adj.2 fun u v => measurable_iff_adj.1 measurable_id (f u) (f v)

/-- Taking a window is measurable. -/
@[fun_prop]
theorem measurable_restrictFin (n : ℕ) :
    Measurable fun G : SimpleGraph ℕ => G.restrictFin n :=
  -- The adjacency equation `restrictFin_adj` is used rather than unfolding `restrictFin` to the
  -- pullback it is defined as.
  measurable_iff_adj.2 fun u v => by
    simp only [restrictFin_adj]
    exact measurable_iff_adj.1 measurable_id (u : ℕ) v

/-- Taking the complement of a simple graph is measurable: each adjacency coordinate of the
complement is the negation of the same coordinate, away from the diagonal. -/
@[fun_prop]
theorem measurable_compl : Measurable (compl : SimpleGraph V → SimpleGraph V) :=
  measurable_iff_adj.2 fun v w => by
    simp only [compl_adj]
    exact measurable_const.and (measurable_iff_adj.1 measurable_id v w).not

/-- The union of two simple graphs depends measurably on the pair: each adjacency coordinate of
the union is the disjunction of the two coordinates. -/
instance instMeasurableSup₂ : MeasurableSup₂ (SimpleGraph V) where
  measurable_sup := measurable_iff_adj.2 fun v w => by
    simp only [sup_adj]
    exact (measurable_iff_adj.1 measurable_fst v w).or (measurable_iff_adj.1 measurable_snd v w)

/-- The intersection of two simple graphs depends measurably on the pair: each adjacency
coordinate of the intersection is the conjunction of the two coordinates. -/
instance instMeasurableInf₂ : MeasurableInf₂ (SimpleGraph V) where
  measurable_inf := measurable_iff_adj.2 fun v w => by
    simp only [inf_adj]
    exact (measurable_iff_adj.1 measurable_fst v w).and (measurable_iff_adj.1 measurable_snd v w)

/-- Erasing the edges at a vertex is measurable: each adjacency coordinate of the result is the
same coordinate of the source or constantly false. -/
@[fun_prop]
theorem measurable_deleteIncidenceSet (v : V) :
    Measurable fun G : SimpleGraph V => G.deleteIncidenceSet v :=
  measurable_iff_adj.2 fun a b => by
    simp only [deleteIncidenceSet_adj]
    exact (measurable_iff_adj.1 measurable_id a b).and measurable_const

/-- Reading the membership of a pair in the edge set is measurable. -/
@[fun_prop]
theorem measurable_mem_edgeSet_apply (e : Sym2 V) :
    Measurable fun G : SimpleGraph V => e ∈ G.edgeSet :=
  (measurable_set_mem e).comp measurable_edgeSet

/-- Reading the membership of every pair in the edge set is measurable. -/
@[fun_prop]
theorem measurable_mem_edgeSet :
    Measurable fun (G : SimpleGraph V) (e : Sym2 V) => e ∈ G.edgeSet :=
  measurable_pi_iff.2 measurable_mem_edgeSet_apply

/-- The graph spanned by a family of truth values indexed by the pairs of vertices depends
measurably on the family. -/
@[fun_prop]
theorem measurable_fromEdgeSet_setOf :
    Measurable fun ω : Sym2 V → Prop => fromEdgeSet {e | ω e} :=
  measurable_fromEdgeSet.comp measurable_setOfPred

open Classical in
/-- Reading a graph as its adjacency array is measurable. -/
@[fun_prop]
theorem measurable_adjArray {V : Type*} :
    Measurable (adjArray : SimpleGraph V → V × V → Bool) :=
  Measurable.of_eval fun ⟨i, j⟩ => by
    simp only [adjArray_apply]
    exact (measurable_of_countable (fun q : Prop => decide q)).comp
      (measurable_iff_adj.1 measurable_id i j)

open Classical in
/-- The indicators that a graph contains each member of a family of graphs depend measurably on
the graph. -/
theorem measurable_decide_le [Countable V] {ι : Type*} (K : ι → SimpleGraph V) :
    Measurable fun (G : SimpleGraph V) (j : ι) ↦ decide (K j ≤ G) :=
  measurable_pi_iff.2 fun j ↦ measurable_to_bool <| by
    convert measurableSet_Ici (K j) using 1
    ext G
    simp

/-! ### Window cylinders -/

/-- The **window cylinders** of graphs on `ℕ`: the events that the window spanned by the first
`n` labels is a prescribed finite graph. -/
def restrictFinCylinders : Set (Set (SimpleGraph ℕ)) :=
  {s | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    s = (fun G : SimpleGraph ℕ => G.restrictFin n) ⁻¹' {H}}

/-- Membership in the window cylinders unfolds to a window and a prescribed finite graph. -/
theorem mem_restrictFinCylinders {s : Set (SimpleGraph ℕ)} :
    s ∈ restrictFinCylinders ↔ ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      s = (fun G : SimpleGraph ℕ => G.restrictFin n) ⁻¹' {H} := Iff.rfl

/-- The event that the length-`n` window is `H` is a window cylinder. -/
theorem preimage_restrictFin_mem_restrictFinCylinders (n : ℕ) (H : SimpleGraph (Fin n)) :
    (fun G : SimpleGraph ℕ => G.restrictFin n) ⁻¹' {H} ∈ restrictFinCylinders := ⟨n, H, rfl⟩

/-- Window cylinders are measurable, since taking a window is measurable and singletons of
finite graphs are measurable. -/
theorem measurableSet_of_mem_restrictFinCylinders {s : Set (SimpleGraph ℕ)}
    (hs : s ∈ restrictFinCylinders) : MeasurableSet s := by
  obtain ⟨n, H, rfl⟩ := hs
  exact measurable_restrictFin n (measurableSet_singleton H)

/-- **The window cylinders are a π-system.** Of two cylinders that meet, the one at the longer
window is contained in the other, because the shorter window is a window of the longer one. -/
theorem isPiSystem_restrictFinCylinders : IsPiSystem restrictFinCylinders :=
  TauCeti.isPiSystem_setOf_preimage_singleton (f := fun n (G : SimpleGraph ℕ) => G.restrictFin n)
    fun m n hmn G G' h => by
      rw [← comap_restrictFin_castLE G hmn, h, comap_restrictFin_castLE]

/-- **The window cylinders generate the sigma-algebra on infinite graphs.** Every adjacency
coordinate is read off the window spanned by the first `max u v + 1` labels, and that window takes
countably many values. -/
theorem generateFrom_restrictFinCylinders :
    MeasurableSpace.generateFrom restrictFinCylinders =
      (inferInstance : MeasurableSpace (SimpleGraph ℕ)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun s hs =>
    measurableSet_of_mem_restrictFinCylinders hs) ?_
  have hid : Measurable[MeasurableSpace.generateFrom restrictFinCylinders]
      (id : SimpleGraph ℕ → SimpleGraph ℕ) := by
    refine measurable_iff_adj.2 fun u v => ?_
    -- The fibres of the window map are cylinders and the graphs on `Fin (max u v + 1)` form a
    -- countable type.  The sigma-algebra on the source is supplied explicitly because it is the
    -- generated one, not the ambient instance.
    have hwin : Measurable[MeasurableSpace.generateFrom restrictFinCylinders]
        fun G : SimpleGraph ℕ => G.restrictFin (max u v + 1) :=
      @measurable_to_countable' _ _ _ _ (MeasurableSpace.generateFrom restrictFinCylinders) _
        fun H => MeasurableSpace.measurableSet_generateFrom
          (preimage_restrictFin_mem_restrictFinCylinders _ H)
    have hu : u < max u v + 1 := Nat.lt_succ_of_le (le_max_left u v)
    have hv : v < max u v + 1 := Nat.lt_succ_of_le (le_max_right u v)
    simpa using measurable_iff_adj.1 hwin ⟨u, hu⟩ ⟨v, hv⟩
  simpa using measurable_iff_comap_le.1 hid

/-- **A finite measure on the graphs on `ℕ` is determined by its windows**: two measures, the first
finite, with the same law of the window on the first `n` labels for every `n`, are equal. -/
theorem measure_ext_of_map_restrictFin {μ ν : Measure (SimpleGraph ℕ)} [IsFiniteMeasure μ]
    (h : ∀ n, μ.map (·.restrictFin n) = ν.map (·.restrictFin n)) : μ = ν := by
  have hmass (n : ℕ) {s : Set (SimpleGraph (Fin n))} (hs : MeasurableSet s) :
      μ ((·.restrictFin n) ⁻¹' s) = ν ((·.restrictFin n) ⁻¹' s) := by
    rw [← Measure.map_apply (measurable_restrictFin n) hs, h, Measure.map_apply
      (measurable_restrictFin n) hs]
  refine ext_of_generate_finite restrictFinCylinders
    generateFrom_restrictFinCylinders.symm isPiSystem_restrictFinCylinders ?_
    (by simpa using hmass 0 MeasurableSet.univ)
  rintro _ ⟨n, H, rfl⟩
  exact hmass n (measurableSet_singleton H)

end SimpleGraph
