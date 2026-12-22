/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Strict ordering of line ensembles

A line configuration with index type `ι` and time type `T` is a continuous map on `ι × T`.
For real-valued curves, a line ensemble is a random variable taking values in this
configuration space. A configuration is strictly ordered if at every time the values
are strictly decreasing in the index (Corwin and Hammond, *Brownian Gibbs property for
Airy line ensembles*, Invent. Math. 195 (2014), Definition 2.1).

For any linearly ordered codomain with closed order relation, the set of strictly ordered
configurations is a G-delta set, and hence Borel,
for countably many curves on a sigma-compact time domain. For finitely many curves on
compact time domains the set is open. Restriction along strictly increasing indices
preserves strict ordering, and so do scaling all curves by one positive constant and adding one
function of time to all of them.
-/

public section

open Set

namespace ContinuousMap

variable {ι T R : Type*} [TopologicalSpace ι] [Preorder ι] [TopologicalSpace T]
  [TopologicalSpace R] [Preorder R]

/-- A continuous configuration is strictly ordered if its values at each time are strictly
antitone in the curve index. -/
def IsStrictlyOrdered (L : C(ι × T, R)) : Prop := ∀ t, StrictAnti (fun i ↦ L (i, t))

/-- Strict ordering is equivalent to strict antitonicity at every time. -/
theorem isStrictlyOrdered_def {L : C(ι × T, R)} :
    L.IsStrictlyOrdered ↔ ∀ t, StrictAnti (fun i ↦ L (i, t)) := Iff.rfl

/-- The values of a strictly ordered configuration are strictly antitone at each time. -/
theorem IsStrictlyOrdered.strictAnti {L : C(ι × T, R)} (h : L.IsStrictlyOrdered) (t : T) :
    StrictAnti (fun i ↦ L (i, t)) := isStrictlyOrdered_def.mp h t

/-- Strict antitonicity at every time implies strict ordering. -/
theorem IsStrictlyOrdered.of_strictAnti {L : C(ι × T, R)}
    (h : ∀ t, StrictAnti (fun i ↦ L (i, t))) : L.IsStrictlyOrdered :=
  isStrictlyOrdered_def.mpr h

/-- Characterization of strict ordering by pairwise comparison at every time. -/
theorem isStrictlyOrdered_iff {L : C(ι × T, R)} :
    L.IsStrictlyOrdered ↔ ∀ ⦃i j : ι⦄, i < j → ∀ t, L (j, t) < L (i, t) := by
  constructor
  · intro h i j hij t
    exact h.strictAnti t hij
  · intro h
    exact .of_strictAnti fun t i j hij ↦ h hij t

/-- Restricting time and reindexing by a strictly monotone continuous map preserves ordering. -/
theorem IsStrictlyOrdered.comp {ι' T' : Type*} [TopologicalSpace ι'] [Preorder ι']
    [TopologicalSpace T'] {L : C(ι × T, R)} (h : L.IsStrictlyOrdered)
    (f : C(ι', ι)) (g : C(T', T)) (hf : StrictMono f) :
    (L.comp (f.prodMap g)).IsStrictlyOrdered := by
  apply IsStrictlyOrdered.of_strictAnti
  intro t
  simpa only [comp_apply, prodMap_apply, Prod.map_apply, Function.comp_def] using
    (h.strictAnti (g t)).comp_strictMono hf

/-- Scaling every curve by the same positive constant and adding the same function of time to
every curve does not change strict ordering. -/
@[simp]
theorem isStrictlyOrdered_smul_add_comp_snd_iff {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {L : C(ι × T, 𝕜)} {c : 𝕜}
    (hc : 0 < c) (φ : C(T, 𝕜)) :
    (c • L + φ.comp ContinuousMap.snd).IsStrictlyOrdered ↔ L.IsStrictlyOrdered := by
  simp [isStrictlyOrdered_def, StrictAnti, hc]

end ContinuousMap

namespace ContinuousMap

variable {ι T R : Type*} [TopologicalSpace ι] [TopologicalSpace T]
  [TopologicalSpace R] [LinearOrder R] [OrderClosedTopology R]

/-- Strict separation of two curves on a compact set of times is an open condition
in the compact-open topology. -/
theorem isOpen_setOfPred_curve_lt {K : Set T} (hK : IsCompact K) (i j : ι) :
    IsOpen {L : C(ι × T, R) | ∀ t ∈ K, L (j, t) < L (i, t)} := by
  let pair (L : C(ι × T, R)) : C(T, R × R) :=
    (L.comp (coev T ι j)).prodMk (L.comp (coev T ι i))
  have hpair : Continuous pair := ContinuousMap.continuous_prodMk.comp
    ((continuous_precomp (coev T ι j)).prodMk (continuous_precomp (coev T ι i)))
  convert (isOpen_setOfPred_mapsTo hK isOpen_lt_prod).preimage hpair
    using 1
  ext L
  simp [pair, MapsTo]

variable [Preorder ι]

/-- If the index set is finite and the time domain is compact, strict ordering is open. -/
theorem isOpen_setOfPred_isStrictlyOrdered [Finite ι] [CompactSpace T] :
    IsOpen {L : C(ι × T, R) | L.IsStrictlyOrdered} := by
  have he : {L : C(ι × T, R) | L.IsStrictlyOrdered} =
      ⋂ i : ι, ⋂ j : ι, ⋂ (_ : i < j), {L | ∀ t ∈ (univ : Set T), L (j, t) < L (i, t)} := by
    ext L
    simp [isStrictlyOrdered_iff]
  rw [he]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_setOfPred_curve_lt isCompact_univ i j

/-- For a countable index set and a sigma-compact time domain, strict ordering is a G-delta
condition in the compact-open topology. -/
theorem isGδ_setOfPred_isStrictlyOrdered [Countable ι] [SigmaCompactSpace T] :
    IsGδ {L : C(ι × T, R) | L.IsStrictlyOrdered} := by
  obtain ⟨K, hK, hcover⟩ := SigmaCompactSpace.exists_compact_covering (X := T)
  have he : {L : C(ι × T, R) | L.IsStrictlyOrdered} =
      ⋂ i : ι, ⋂ j : ι, ⋂ (_ : i < j), ⋂ n : ℕ, {L | ∀ t ∈ K n, L (j, t) < L (i, t)} := by
    ext L
    simp only [mem_ofPred_eq, mem_iInter, isStrictlyOrdered_iff, ← Set.forall_mem_iUnion,
      hcover, Set.forall_mem_univ]
  rw [he]
  exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦
    .iInter_of_isOpen fun n ↦ isOpen_setOfPred_curve_lt (hK n) i j

/-- The strict ordering event is Borel for countably many curves on a sigma-compact time domain. -/
@[measurability]
theorem measurableSet_isStrictlyOrdered [Countable ι] [SigmaCompactSpace T] :
    MeasurableSet {L : C(ι × T, R) | L.IsStrictlyOrdered} :=
  isGδ_setOfPred_isStrictlyOrdered.measurableSet

end ContinuousMap
