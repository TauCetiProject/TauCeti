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
compact time domains the set is open. For infinitely many discrete linearly ordered indices
and a nonempty time domain, it has empty interior. Restriction along strictly increasing indices
preserves strict ordering, and so do scaling all curves by one positive constant and adding or
subtracting one function of time.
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

/-- Scaling every curve by the same positive constant does not change strict ordering. -/
@[simp]
theorem isStrictlyOrdered_smul_iff {𝕜 : Type*} [Zero 𝕜] [Preorder 𝕜] [SMul 𝕜 R]
    [ContinuousConstSMul 𝕜 R] [PosSMulStrictMono 𝕜 R] [PosSMulReflectLT 𝕜 R] {L : C(ι × T, R)}
    {c : 𝕜} (hc : 0 < c) : (c • L).IsStrictlyOrdered ↔ L.IsStrictlyOrdered := by
  simp [isStrictlyOrdered_def, StrictAnti, smul_lt_smul_iff_of_pos_left hc]

/-- Adding the same function of time to every curve does not change strict ordering. -/
@[simp]
theorem isStrictlyOrdered_add_comp_snd_iff [Add R] [ContinuousAdd R] [AddRightStrictMono R]
    [AddRightReflectLT R] {L : C(ι × T, R)} (φ : C(T, R)) :
    (L + φ.comp ContinuousMap.snd).IsStrictlyOrdered ↔ L.IsStrictlyOrdered := by
  simp [isStrictlyOrdered_def, StrictAnti]

/-- Subtracting the same function of time from every curve does not change strict ordering. -/
@[simp]
theorem isStrictlyOrdered_sub_comp_snd_iff [AddGroup R] [ContinuousSub R] [AddRightStrictMono R]
    {L : C(ι × T, R)} (φ : C(T, R)) :
    (L - φ.comp ContinuousMap.snd).IsStrictlyOrdered ↔ L.IsStrictlyOrdered := by
  simp [isStrictlyOrdered_def, StrictAnti]

end ContinuousMap

namespace ContinuousMap

/-- For an infinite discrete linearly ordered index set and any nonempty time domain,
strict ordering has empty interior in the compact-open topology. This holds even when
the time domain is compact, where finite index sets give an open ordering condition
for values in a linear order with closed order relation. -/
theorem interior_setOfPred_isStrictlyOrdered_eq_empty {ι T R : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] [LinearOrder ι] [Infinite ι] [TopologicalSpace T] [Nonempty T]
    [TopologicalSpace R] [Preorder R] :
    interior {L : C(ι × T, R) | L.IsStrictlyOrdered} = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun L hL ↦ ?_
  obtain ⟨S, hS, hK, hsub⟩ := ContinuousMap.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL)
  have hfin : (⋃ p ∈ S, Prod.fst '' p.1).Finite := by
    refine hS.biUnion fun ⟨K, U⟩ h ↦ ?_
    exact isCompact_iff_finite.mp ((hK K U h).1.image continuous_fst)
  obtain ⟨i, hi⟩ := hfin.exists_notMem
  obtain ⟨j, hj⟩ := exists_ne i
  let f : ι → ι := Function.update id i j
  let M : C(ι × T, R) :=
    L.comp (prodMap ⟨f, continuous_of_discreteTopology⟩ (ContinuousMap.id T))
  have hM_apply (k : ι) (t : T) : M (k, t) = L (f k, t) := by simp [M, Prod.map_apply]
  have hM : M.IsStrictlyOrdered := by
    apply hsub
    intro K U h ⟨k, t⟩ hx
    have hxi : k ≠ i := by
      rintro rfl
      exact hi (mem_biUnion h ⟨(k, t), hx, rfl⟩)
    rw [hM_apply]
    simpa [f, hxi] using (hK K U h).2.2 hx
  obtain ⟨t⟩ := ‹Nonempty T›
  apply hj
  apply (hM.strictAnti t).injective
  simp [hM_apply, f, hj]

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
