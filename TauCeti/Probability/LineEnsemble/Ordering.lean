/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strict ordering of line ensembles

A line configuration with index type `ι` and time type `T` is a continuous map on `ι × T`.
For real-valued curves, a line ensemble is a random variable taking values in this
configuration space. A configuration is strictly ordered if at every time the values
are strictly decreasing in the index (Corwin and Hammond, *Brownian Gibbs property for
Airy line ensembles*, Invent. Math. 195 (2014), Definition 2.1).

We show that the set of strictly ordered configurations is a G-delta set, and hence Borel,
for countably many curves on a sigma-compact time domain. For finitely many curves on
compact time domains the set is open. Restriction along strictly increasing indices
preserves strict ordering.
-/

public section

open Set

namespace ContinuousMap

variable {ι T R : Type*} [TopologicalSpace ι] [Preorder ι] [TopologicalSpace T]
  [TopologicalSpace R] [Preorder R]

/-- A continuous configuration is strictly ordered if its values at each time are strictly
antitone in the curve index. -/
def IsStrictlyOrdered (L : C(ι × T, R)) : Prop := ∀ t, StrictAnti (fun i ↦ L (i, t))

/-- Characterization of strict ordering by pairwise comparison at every time. -/
theorem isStrictlyOrdered_iff {L : C(ι × T, R)} :
    L.IsStrictlyOrdered ↔ ∀ ⦃i j : ι⦄, i < j → ∀ t, L (j, t) < L (i, t) := by
  constructor
  · intro h i j hij t
    exact h t hij
  · intro h t i j hij
    exact h hij t

/-- Restricting time and reindexing by a strictly monotone continuous map preserves ordering. -/
theorem IsStrictlyOrdered.comp {ι' T' : Type*} [TopologicalSpace ι'] [Preorder ι']
    [TopologicalSpace T'] {L : C(ι × T, R)} (h : L.IsStrictlyOrdered)
    (f : C(ι', ι)) (g : C(T', T)) (hf : StrictMono f) :
    (L.comp (f.prodMap g)).IsStrictlyOrdered := by
  intro t i j hij
  exact h (g t) (hf hij)

end ContinuousMap

namespace ContinuousMap

variable {ι T : Type*} [TopologicalSpace ι] [TopologicalSpace T]

/-- Strict separation of two real-valued curves on a compact set of times is an open condition
in the compact-open topology. -/
theorem isOpen_setOf_curve_lt {K : Set T} (hK : IsCompact K) (i j : ι) :
    IsOpen {L : C(ι × T, ℝ) | ∀ t ∈ K, L (j, t) < L (i, t)} := by
  let atIndex (k : ι) : C(T, ι × T) := (const T k).prodMk (ContinuousMap.id T)
  let pair (L : C(ι × T, ℝ)) : C(T, ℝ × ℝ) := (L.comp (atIndex j)).prodMk (L.comp (atIndex i))
  have hpair : Continuous pair := ContinuousMap.continuous_prodMk.comp
    ((continuous_precomp (atIndex j)).prodMk (continuous_precomp (atIndex i)))
  exact (isOpen_setOfPred_mapsTo hK (isOpen_lt continuous_fst continuous_snd)).preimage hpair

variable [Preorder ι]

/-- If the index set is finite and the time domain is compact, strict ordering is open. -/
theorem isOpen_setOf_isStrictlyOrdered [Finite ι] [CompactSpace T] :
    IsOpen {L : C(ι × T, ℝ) | L.IsStrictlyOrdered} := by
  have he : {L : C(ι × T, ℝ) | L.IsStrictlyOrdered} =
      ⋂ i : ι, ⋂ j : ι, ⋂ (_ : i < j), {L | ∀ t ∈ (univ : Set T), L (j, t) < L (i, t)} := by
    ext L
    simp [isStrictlyOrdered_iff]
  rw [he]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_setOf_curve_lt isCompact_univ i j

/-- For a countable index set and a sigma-compact time domain, strict ordering is a G-delta
condition in the compact-open topology. -/
theorem isGδ_setOf_isStrictlyOrdered [Countable ι] [SigmaCompactSpace T] :
    IsGδ {L : C(ι × T, ℝ) | L.IsStrictlyOrdered} := by
  obtain ⟨K, hK, hcover⟩ := SigmaCompactSpace.exists_compact_covering (X := T)
  have he : {L : C(ι × T, ℝ) | L.IsStrictlyOrdered} =
      ⋂ i : ι, ⋂ j : ι, ⋂ (_ : i < j), ⋂ n : ℕ, {L | ∀ t ∈ K n, L (j, t) < L (i, t)} := by
    ext L
    simp only [mem_ofPred_eq, mem_iInter, isStrictlyOrdered_iff]
    constructor
    · intro h i j hij n t _
      exact h hij t
    · intro h i j hij t
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover ▸ mem_univ t)
      exact h i j hij n t hn
  rw [he]
  exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦
    .iInter_of_isOpen fun n ↦ isOpen_setOf_curve_lt (hK n) i j

/-- The strict ordering event is Borel for countably many curves on a sigma-compact time domain. -/
@[measurability]
theorem measurableSet_isStrictlyOrdered [Countable ι] [SigmaCompactSpace T] :
    MeasurableSet {L : C(ι × T, ℝ) | L.IsStrictlyOrdered} :=
  isGδ_setOf_isStrictlyOrdered.measurableSet

end ContinuousMap
