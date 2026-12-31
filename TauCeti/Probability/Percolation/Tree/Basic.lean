/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Cutset
public import TauCeti.Data.List.CommonPrefix
public import TauCeti.Combinatorics.Tree.KeptSubtree
public import TauCeti.Probability.Distributions.SetBernoulli
public import TauCeti.Probability.Percolation.CriticalParameter
public import TauCeti.Probability.StochasticOrder.UpperSets

import TauCeti.Combinatorics.Tree.Plane.LocalTopology
import TauCeti.Data.List.Prefix.Finset

/-!
# Bernoulli bond percolation on a locally finite tree

Let `T` be a locally finite plane tree in the Ulam–Harris coding. A non-root vertex `x` stands for
the edge from `x` to its parent, so a bond configuration is a set `ω` of words, read only at the
non-root vertices of `T`. In Bernoulli(`p`) bond percolation each edge is open with probability `p`,
independently: the configuration is Mathlib's Bernoulli random set of the non-root vertices.

The open cluster of the root is the set of vertices all of whose non-root prefixes are open, and
the percolation probability `θ_T(p)` is the probability that this cluster is infinite. The critical
probability `p_c(T)` is the supremum of the parameters with `θ_T(p) = 0`. These are the tree
analogues of `TauCeti.bondPercolation`, `TauCeti.percolationProb` and `TauCeti.criticalProb` on
`ℤ^d`. Since the open cluster is closed under prefixes, it is infinite exactly when it reaches every
depth; this gives measurability of the event and the approximation of `θ_T(p)` by the probabilities
of reaching depth `n`, which only depend on the generation `n` of `T`.

The part of the open cluster below one of its vertices `u` is the open cluster of the subtree at
`u`, and renumbering the open cluster gives the kept tree `T.keptTree ω`, which is finite exactly
when the cluster is.

## Main definitions

* `TauCeti.LocallyFiniteTree.percolationLaw T p`: the law of the set of open non-root vertices.
* `TauCeti.LocallyFiniteTree.rootCluster T ω`: the open cluster of the root in the configuration
  `ω`.
* `TauCeti.LocallyFiniteTree.reachLevel T n`: the event that the open cluster of the root has a
  vertex of depth `n`.
* `TauCeti.LocallyFiniteTree.percolationProb T p`: the percolation probability `θ_T(p)`.
* `TauCeti.LocallyFiniteTree.criticalProb T`: the critical probability `p_c(T)`.

## Main statements

* `TauCeti.LocallyFiniteTree.infinite_rootCluster_iff`: the open cluster is infinite exactly when
  it reaches every depth.
* `TauCeti.LocallyFiniteTree.percolationLaw_setOf_mem_rootCluster_and_mem`: two vertices `x` and
  `y` are both joined to the root by open paths with probability `p ^ (|x| + |y| - |x ∧ y|)`, where
  `|x ∧ y|` is the length of their longest common prefix.
* `TauCeti.LocallyFiniteTree.append_mem_rootCluster_iff`: the open cluster below a vertex `u` of the
  cluster is the open cluster of the subtree at `u`.
* `TauCeti.LocallyFiniteTree.isFinite_keptTree_iff_finite_rootCluster`: the tree of open edges is
  finite exactly when the open cluster is.
* `TauCeti.LocallyFiniteTree.percolationLaw_setOf_mem_rootCluster`: a vertex `x` is joined to the
  root by an open path with probability `p ^ |x|`.
* `TauCeti.LocallyFiniteTree.stochasticLE_percolationLaw`,
  `TauCeti.LocallyFiniteTree.percolationProb_mono`: the configurations increase stochastically
  with `p`, so `θ_T` is nondecreasing.
* `TauCeti.LocallyFiniteTree.antitone_percolationLaw_real_reachLevel`,
  `TauCeti.LocallyFiniteTree.tendsto_percolationLaw_real_reachLevel`: the probabilities of reaching
  depth `n` decrease to `θ_T(p)`.
* `TauCeti.LocallyFiniteTree.percolationLaw_reachLevel_congr`: the probability of reaching depth
  `n` only depends on the vertices of depth `n`.
* `TauCeti.LocallyFiniteTree.percolationProb_eq_zero_of_isFinite`,
  `TauCeti.LocallyFiniteTree.percolationProb_one_of_not_isFinite`: `θ_T ≡ 0` on a finite tree, and
  `θ_T(1) = 1` on an infinite one.
* `TauCeti.LocallyFiniteTree.percolationProb_eq_setBernoulli_real_keptTree`: `θ_T(p)` is the
  probability that the tree of open edges is infinite, for a Bernoulli random set of words that need
  not be chosen in terms of `T`.
* `TauCeti.LocallyFiniteTree.measurable_percolationProb`: `θ_T(p)` is a measurable function of the
  tree `T`.
* `TauCeti.LocallyFiniteTree.ofReal_percolationProb_le_tsum`: the first-moment bound
  `θ_T(p) ≤ ∑_{x ∈ C} p ^ |x|` for every cutset `C`.
* `TauCeti.LocallyFiniteTree.percolationProb_eq_zero_of_lt_criticalProb`,
  `TauCeti.LocallyFiniteTree.percolationProb_pos_of_criticalProb_lt`: `θ_T(p) = 0` below `p_c(T)`
  and `0 < θ_T(p)` above it.
* `TauCeti.LocallyFiniteTree.ofReal_percolationProb_le_cutset`: the first-moment bound for the
  infimum of these sums over all cutsets, the quantity that defines the branching number.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.2: the coupling proving monotonicity (p. 140), Proposition 5.8 (p. 139) and (5.6) (p. 140).
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Filter Topology
open scoped ENNReal

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree)

/-! ### The percolation law and the open cluster -/

/-- Bernoulli(`p`) bond percolation on `T`: the law of the random set of open non-root vertices,
each open with probability `p` independently. A non-root vertex stands for the edge to its
parent. -/
noncomputable def percolationLaw (p : I) : Measure (Set (List ℕ)) :=
  setBer({x : List ℕ | T.IsVertex x ∧ x ≠ []}, p)

theorem percolationLaw_def (p : I) :
    T.percolationLaw p = setBer({x : List ℕ | T.IsVertex x ∧ x ≠ []}, p) :=
  (rfl)

instance (p : I) : IsProbabilityMeasure (T.percolationLaw p) := by
  rw [percolationLaw_def]
  infer_instance

/-- At `p = 0` every edge is closed. -/
@[simp] theorem percolationLaw_zero : T.percolationLaw 0 = Measure.dirac ∅ := by
  simp [percolationLaw_def]

/-- At `p = 1` every edge is open. -/
@[simp] theorem percolationLaw_one :
    T.percolationLaw 1 = Measure.dirac {x : List ℕ | T.IsVertex x ∧ x ≠ []} := by
  simp [percolationLaw_def]

/-- The open cluster of the root in the configuration `ω`: the vertices of `T` all of whose
non-root prefixes are open. -/
def rootCluster (ω : Set (List ℕ)) : Set (List ℕ) :=
  {x | T.IsVertex x ∧ ∀ y, y <+: x → y ≠ [] → y ∈ ω}

variable {T} {ω ω' : Set (List ℕ)} {x y : List ℕ}

@[simp] theorem mem_rootCluster :
    x ∈ T.rootCluster ω ↔ T.IsVertex x ∧ ∀ y, y <+: x → y ≠ [] → y ∈ ω :=
  Iff.rfl

theorem isVertex_of_mem_rootCluster (hx : x ∈ T.rootCluster ω) : T.IsVertex x :=
  hx.1

/-- The root always belongs to its open cluster. -/
theorem nil_mem_rootCluster : [] ∈ T.rootCluster ω :=
  ⟨T.isVertex_nil, fun _ hy hne ↦ (hne (List.prefix_nil.1 hy)).elim⟩

/-- The open cluster is closed under prefixes. -/
theorem mem_rootCluster_of_prefix (hyx : y <+: x) (hx : x ∈ T.rootCluster ω) :
    y ∈ T.rootCluster ω :=
  ⟨hx.1.of_prefix hyx, fun z hzy hz ↦ hx.2 z (hzy.trans hyx) hz⟩

/-- A child belongs to the open cluster exactly when its parent does and the edge between them is
an open edge of the tree. -/
@[simp high] theorem append_singleton_mem_rootCluster_iff {j : ℕ} :
    x ++ [j] ∈ T.rootCluster ω ↔
      x ∈ T.rootCluster ω ∧ T.IsVertex (x ++ [j]) ∧ x ++ [j] ∈ ω := by
  refine ⟨fun h ↦ ⟨mem_rootCluster_of_prefix (List.prefix_append x [j]) h, h.1,
    h.2 _ List.prefix_rfl (by simp)⟩, fun ⟨hx, hT, hω⟩ ↦ ⟨hT, fun y hy hne ↦ ?_⟩⟩
  rcases List.prefix_concat_iff.1 hy with rfl | hy
  exacts [hω, hx.2 y hy hne]

/-- The part of the open cluster below a vertex `u` of the cluster is the open cluster of the
subtree at `u`, for the configuration read below `u`. -/
theorem append_mem_rootCluster_iff {u v : List ℕ} :
    u ++ v ∈ T.rootCluster ω ↔
      u ∈ T.rootCluster ω ∧ v ∈ (u.foldl child T).rootCluster {y | u ++ y ∈ ω} := by
  induction v using List.reverseRecOn with
  | nil => simp only [List.append_nil, nil_mem_rootCluster, and_true]
  | append_singleton v k ih =>
    rw [← List.append_assoc, append_singleton_mem_rootCluster_iff, ih,
      append_singleton_mem_rootCluster_iff, List.append_assoc, isVertex_append_iff_foldl_child,
      Set.mem_ofPred_eq]
    have hu : u ∈ T.rootCluster ω → T.IsVertex u := isVertex_of_mem_rootCluster
    tauto

/-- The part of the open cluster below the child `[j]` of the root is the open cluster of the
subtree at `[j]`, for the configuration read below `[j]`, when the edge to `[j]` is open. -/
@[simp high] theorem cons_mem_rootCluster_iff {j : ℕ} :
    j :: x ∈ T.rootCluster ω ↔
      T.IsVertex [j] ∧ [j] ∈ ω ∧ x ∈ (T.child j).rootCluster {y | j :: y ∈ ω} := by
  have hj : [j] ∈ T.rootCluster ω ↔ T.IsVertex [j] ∧ [j] ∈ ω :=
    (append_singleton_mem_rootCluster_iff (x := [])).trans (and_iff_right nil_mem_rootCluster)
  exact (append_mem_rootCluster_iff (u := [j])).trans (by rw [hj, and_assoc]; rfl)

/-- The open cluster only depends on the configuration at the non-root vertices of `T`. -/
theorem rootCluster_congr (h : ∀ x, T.IsVertex x → x ≠ [] → (x ∈ ω ↔ x ∈ ω')) :
    T.rootCluster ω = T.rootCluster ω' := by
  ext x
  exact and_congr_right fun hx ↦ forall_congr' fun y ↦ imp_congr_right fun hyx ↦
    forall_congr' fun hy ↦ h y (hx.of_prefix hyx) hy

/-- The open cluster ignores the configuration outside the non-root vertices of `T`. -/
@[simp] theorem rootCluster_inter_setOf_isVertex :
    T.rootCluster (ω ∩ {x | T.IsVertex x ∧ x ≠ []}) = T.rootCluster ω :=
  rootCluster_congr fun _ hx hne ↦ by simp [hx, hne]

/-- Opening more edges enlarges the open cluster. -/
@[gcongr] theorem rootCluster_mono (h : ω ⊆ ω') : T.rootCluster ω ⊆ T.rootCluster ω' :=
  fun _ hx ↦ ⟨hx.1, fun y hyx hy ↦ h (hx.2 y hyx hy)⟩

/-- When every edge is closed, the open cluster is the root alone. -/
@[simp] theorem rootCluster_empty : T.rootCluster ∅ = {[]} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ nil_mem_rootCluster⟩
  by_contra hne
  exact hx.2 x List.prefix_rfl hne

variable (T) in
/-- When every edge is open, the open cluster is the whole vertex set. -/
@[simp] theorem rootCluster_setOf_isVertex :
    T.rootCluster {x | T.IsVertex x ∧ x ≠ []} = {x | T.IsVertex x} := by
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun y hyx hy ↦ ⟨hx.of_prefix hyx, hy⟩⟩⟩

/-- The open cluster of a finite tree is finite. -/
theorem IsFinite.finite_rootCluster (hT : T.IsFinite) (ω : Set (List ℕ)) :
    (T.rootCluster ω).Finite :=
  (isFinite_iff.1 hT).subset fun _ ↦ isVertex_of_mem_rootCluster

variable (T) in
/-- The tree obtained by keeping the open edges is finite exactly when the open cluster is. -/
theorem isFinite_keptTree_iff_finite_rootCluster (ω : Set (List ℕ)) :
    (T.keptTree ω).IsFinite ↔ (T.rootCluster ω).Finite :=
  T.isFinite_keptTree_iff ω

/-- An infinite open cluster meets every cutset. -/
theorem IsCutset.exists_mem_rootCluster {C : Set (List ℕ)} (hC : T.IsCutset C)
    (hω : (T.rootCluster ω).Infinite) : ∃ x ∈ C, x ∈ T.rootCluster ω := by
  obtain ⟨r, hr, hrmem⟩ := T.exists_isRay_forall_mem (fun _ ↦ isVertex_of_mem_rootCluster)
    (fun _ _ ↦ mem_rootCluster_of_prefix) hω
  obtain ⟨n, hn⟩ := hC.exists_apply_mem hr
  exact ⟨r n, hn, hrmem n⟩

/-- The open cluster of the root is infinite exactly when it has vertices of every depth. -/
theorem infinite_rootCluster_iff :
    (T.rootCluster ω).Infinite ↔ ∀ n, ∃ x ∈ T.rootCluster ω, x.length = n := by
  refine ⟨fun hinf n ↦ ?_, fun h hfin ↦ ?_⟩
  · obtain ⟨r, hr, hrmem⟩ := T.exists_isRay_forall_mem (U := T.rootCluster ω)
      (fun _ hx ↦ hx.1) (fun _ _ hxy hy ↦ mem_rootCluster_of_prefix hxy hy) hinf
    exact ⟨r n, hrmem n, hr.length_apply n⟩
  · obtain ⟨B, hB⟩ := (hfin.image List.length).bddAbove
    obtain ⟨x, hx, hxl⟩ := h (B + 1)
    have := hB ⟨x, hx, hxl⟩
    omega

/-! ### Measurability -/

/-- The event that a given word lies in the open cluster is measurable. -/
theorem measurableSet_setOf_mem_rootCluster (x : List ℕ) :
    MeasurableSet {ω : Set (List ℕ) | x ∈ T.rootCluster ω} := by
  simp only [mem_rootCluster]
  exact measurableSet_setOfPred.2 <| measurable_const.and <| Measurable.forall fun y ↦
    measurable_const.imp <| measurable_const.imp <| measurable_set_mem y

variable (T) in
/-- The event that the open cluster of the root has a vertex of depth `n`. -/
def reachLevel (n : ℕ) : Set (Set (List ℕ)) :=
  {ω | ∃ x ∈ T.rootCluster ω, x.length = n}

@[simp] theorem mem_reachLevel {n : ℕ} :
    ω ∈ T.reachLevel n ↔ ∃ x ∈ T.rootCluster ω, x.length = n :=
  Iff.rfl

variable (T) in
/-- The open cluster always reaches depth `0`. -/
@[simp] theorem reachLevel_zero : T.reachLevel 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ ⟨[], nil_mem_rootCluster, rfl⟩

variable (T) in
/-- An open cluster reaching depth `n` reaches every smaller depth. -/
theorem antitone_reachLevel : Antitone T.reachLevel := by
  intro m n hmn ω ⟨x, hx, hxl⟩
  exact ⟨x.take m, mem_rootCluster_of_prefix (List.take_prefix m x) hx, by simp [hxl, hmn]⟩

variable (T) in
/-- The open cluster is infinite exactly when it reaches every depth. -/
theorem iInter_reachLevel :
    ⋂ n, T.reachLevel n = {ω : Set (List ℕ) | (T.rootCluster ω).Infinite} := by
  ext ω
  simp only [Set.mem_iInter, mem_reachLevel, Set.mem_ofPred_eq, infinite_rootCluster_iff]

variable (T) in
theorem measurableSet_reachLevel (n : ℕ) : MeasurableSet (T.reachLevel n) := by
  have : T.reachLevel n =
      ⋃ x ∈ {x : List ℕ | x.length = n}, {ω : Set (List ℕ) | x ∈ T.rootCluster ω} := by
    ext ω
    simp only [mem_reachLevel, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact exists_congr fun _ ↦ and_comm
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ ↦
    measurableSet_setOf_mem_rootCluster x

variable (T) in
/-- The event that the open cluster of the root is infinite is measurable. -/
theorem measurableSet_setOf_infinite_rootCluster :
    MeasurableSet {ω : Set (List ℕ) | (T.rootCluster ω).Infinite} := by
  rw [← iInter_reachLevel]
  exact MeasurableSet.iInter T.measurableSet_reachLevel

variable (T) in
/-- Opening more edges keeps an infinite open cluster infinite. -/
theorem isUpperSet_setOf_infinite_rootCluster :
    IsUpperSet {ω : Set (List ℕ) | (T.rootCluster ω).Infinite} :=
  fun _ _ h hω ↦ hω.mono (rootCluster_mono h)

/-! ### Connection probabilities and the first-moment bound -/

/-- Two vertices `x` and `y` are both joined to the root by open paths with probability
`p ^ (|x| + |y| - |x ∧ y|)`, where `|x ∧ y|` is the length of their longest common prefix. -/
theorem percolationLaw_setOf_mem_rootCluster_and_mem (p : I) (hx : T.IsVertex x)
    (hy : T.IsVertex y) :
    T.percolationLaw p {ω | x ∈ T.rootCluster ω ∧ y ∈ T.rootCluster ω} =
      (toNNReal p : ℝ≥0∞) ^ (x.length + y.length - x.commonPrefixLength y) := by
  set F := (Finset.Icc 1 x.length).image x.take ∪ (Finset.Icc 1 y.length).image y.take
  have hset : {ω : Set (List ℕ) | x ∈ T.rootCluster ω ∧ y ∈ T.rootCluster ω} =
      {ω | (F : Set (List ℕ)) ⊆ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_rootCluster, hx, hy, true_and, Set.subset_def,
      Finset.mem_coe, F, Finset.mem_union, List.mem_image_take_Icc_one_length, or_imp, forall_and,
      and_imp]
  have hsub : (F : Set (List ℕ)) ⊆ {z | T.IsVertex z ∧ z ≠ []} := fun z hz ↦ by
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hz) with hz | hz <;>
      have hz := List.mem_image_take_Icc_one_length.1 hz
    · exact ⟨hx.of_prefix hz.1, hz.2⟩
    · exact ⟨hy.of_prefix hz.1, hz.2⟩
  rw [hset, percolationLaw_def, setBernoulli_setOf_subset p hsub, Finset.card_union,
    List.card_image_take_inter_image_take, List.card_image_take_Icc_one_length,
    List.card_image_take_Icc_one_length]

/-- Two vertices `x` and `y` are both joined to the root by open paths with probability
`p ^ (|x| + |y| - |x ∧ y|)`, where `|x ∧ y|` is the length of their longest common prefix. -/
theorem percolationLaw_real_setOf_mem_rootCluster_and_mem (p : I) (hx : T.IsVertex x)
    (hy : T.IsVertex y) :
    (T.percolationLaw p).real {ω | x ∈ T.rootCluster ω ∧ y ∈ T.rootCluster ω} =
      (p : ℝ) ^ (x.length + y.length - x.commonPrefixLength y) := by
  rw [measureReal_def, percolationLaw_setOf_mem_rootCluster_and_mem p hx hy]
  simp

/-- A vertex `x` is joined to the root by an open path with probability `p ^ |x|`. -/
theorem percolationLaw_setOf_mem_rootCluster (p : I) (hx : T.IsVertex x) :
    T.percolationLaw p {ω | x ∈ T.rootCluster ω} = (toNNReal p : ℝ≥0∞) ^ x.length := by
  simpa only [and_self, List.commonPrefixLength_self, Nat.add_sub_cancel] using
    percolationLaw_setOf_mem_rootCluster_and_mem p hx hx

/-- A vertex `x` is joined to the root by an open path with probability `p ^ |x|`. -/
theorem percolationLaw_real_setOf_mem_rootCluster (p : I) (hx : T.IsVertex x) :
    (T.percolationLaw p).real {ω | x ∈ T.rootCluster ω} = (p : ℝ) ^ x.length := by
  simpa only [and_self, List.commonPrefixLength_self, Nat.add_sub_cancel] using
    percolationLaw_real_setOf_mem_rootCluster_and_mem p hx hx

/-! ### The percolation probability -/

variable (T) in
/-- The percolation probability `θ_T(p)`: the probability that the open cluster of the root is
infinite. -/
noncomputable def percolationProb (p : I) : ℝ :=
  (T.percolationLaw p).real {ω | (T.rootCluster ω).Infinite}

variable (T) in
theorem percolationProb_def (p : I) :
    T.percolationProb p = (T.percolationLaw p).real {ω | (T.rootCluster ω).Infinite} :=
  (rfl)

variable (T) in
theorem percolationProb_nonneg (p : I) : 0 ≤ T.percolationProb p :=
  measureReal_nonneg

variable (T) in
theorem percolationProb_le_one (p : I) : T.percolationProb p ≤ 1 :=
  measureReal_le_one

variable (T) in
/-- The percolation laws are stochastically ordered in `p`: for `p ≤ q`, every measurable
increasing event (an upper set of configurations) has probability under `percolationLaw p` at most
its probability under `percolationLaw q`. -/
theorem stochasticLE_percolationLaw {p q : I} (hpq : p ≤ q) :
    StochasticLE (T.percolationLaw p) (T.percolationLaw q) := by
  rw [percolationLaw_def, percolationLaw_def]
  exact stochasticLE_setBernoulli hpq

variable (T) in
/-- The percolation probability is nondecreasing in `p`. -/
theorem percolationProb_mono : Monotone T.percolationProb := fun _ _ hpq ↦ by
  simp only [percolationProb_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) <| (T.stochasticLE_percolationLaw hpq).measure_le
    T.measurableSet_setOf_infinite_rootCluster T.isUpperSet_setOf_infinite_rootCluster

variable (T) in
/-- The probability that the open cluster reaches depth `n` is nonincreasing in `n`. -/
theorem antitone_percolationLaw_real_reachLevel (p : I) :
    Antitone fun n ↦ (T.percolationLaw p).real (T.reachLevel n) :=
  fun _ _ hmn ↦ measureReal_mono (T.antitone_reachLevel hmn)

variable (T) in
/-- The probability that the open cluster reaches depth `n` tends to `θ_T(p)`. -/
theorem tendsto_percolationLaw_real_reachLevel (p : I) :
    Tendsto (fun n ↦ (T.percolationLaw p).real (T.reachLevel n)) atTop
      (𝓝 (T.percolationProb p)) := by
  have h := tendsto_measure_iInter_atTop (μ := T.percolationLaw p)
    (fun n ↦ (T.measurableSet_reachLevel n).nullMeasurableSet) T.antitone_reachLevel
    ⟨0, measure_ne_top _ _⟩
  rw [iInter_reachLevel] at h
  simp only [percolationProb_def, measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- Whether the open cluster reaches depth `n` only depends on the vertices of depth `n`. -/
theorem reachLevel_congr {T' : LocallyFiniteTree} {n : ℕ}
    (h : ∀ x : List ℕ, x.length = n → (T.IsVertex x ↔ T'.IsVertex x)) :
    T.reachLevel n = T'.reachLevel n := by
  ext ω
  simp only [mem_reachLevel, mem_rootCluster]
  exact exists_congr fun x ↦ ⟨fun ⟨⟨hx, hω⟩, hxl⟩ ↦ ⟨⟨(h x hxl).1 hx, hω⟩, hxl⟩,
    fun ⟨⟨hx, hω⟩, hxl⟩ ↦ ⟨⟨(h x hxl).2 hx, hω⟩, hxl⟩⟩

/-- The probability that the open cluster reaches depth `n` only depends on the vertices of depth
`n`: two trees with the same such vertices give it the same probability. -/
theorem percolationLaw_reachLevel_congr {T' : LocallyFiniteTree} {n : ℕ}
    (h : ∀ x : List ℕ, x.length = n → (T.IsVertex x ↔ T'.IsVertex x)) (p : I) :
    T.percolationLaw p (T.reachLevel n) = T'.percolationLaw p (T'.reachLevel n) := by
  rw [← reachLevel_congr h]
  -- The event reads the configuration only on the prefixes of the vertices of depth `n`, which
  -- are vertices of both trees.
  let W := {y : List ℕ // ∃ x, T.IsVertex x ∧ x.length = n ∧ y <+: x}
  let e : W ↪ List ℕ := Function.Embedding.subtype _
  let S : Set (Set W) :=
    {s | ∃ x : List ℕ, x.length = n ∧ T.IsVertex x ∧ ∀ y : W, y.val <+: x → y.val ≠ [] → y ∈ s}
  have hpre : T.reachLevel n = (fun ω ↦ e ⁻¹' ω) ⁻¹' S := by
    ext ω
    simp only [mem_reachLevel, mem_rootCluster, Set.mem_preimage, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, hω⟩, hxl⟩
      exact ⟨x, hxl, hx, fun y hyx hy ↦ hω y hyx hy⟩
    · rintro ⟨x, hxl, hx, hω⟩
      exact ⟨x, ⟨hx, fun y hyx hy ↦ hω ⟨y, x, hx, hxl, hyx⟩ hyx hy⟩, hxl⟩
  have hS : MeasurableSet S :=
    measurableSet_setOfPred.2 <| Measurable.exists fun _ ↦ measurable_const.and <|
      measurable_const.and <| Measurable.forall fun y ↦
        measurable_const.imp <| measurable_const.imp <| measurable_set_mem y
  have hmeas : Measurable fun ω : Set (List ℕ) ↦ e ⁻¹' ω :=
    measurable_set_iff.2 fun i ↦ measurable_set_mem (e i)
  have key (U : LocallyFiniteTree) : U.percolationLaw p ((fun ω ↦ e ⁻¹' ω) ⁻¹' S) =
      setBer(e ⁻¹' {x : List ℕ | U.IsVertex x ∧ x ≠ []}, p) S := by
    rw [← Measure.map_apply hmeas hS, percolationLaw_def, map_preimage_setBernoulli]
  have hu : e ⁻¹' {x : List ℕ | T.IsVertex x ∧ x ≠ []} =
      e ⁻¹' {x : List ℕ | T'.IsVertex x ∧ x ≠ []} := by
    refine Set.ext fun ⟨y, x, hx, hxl, hyx⟩ ↦ and_congr_left fun _ ↦ ?_
    exact iff_of_true (hx.of_prefix hyx) (((h x hxl).1 hx).of_prefix hyx)
  rw [hpre, key, key, hu]

variable (T) in
/-- At `p = 0` the open cluster is the root alone, so `θ_T(0) = 0`. -/
@[simp] theorem percolationProb_zero : T.percolationProb 0 = 0 := by
  simp [percolationProb_def, measureReal_def,
    Measure.dirac_apply' _ T.measurableSet_setOf_infinite_rootCluster]

/-- On a finite tree the open cluster is finite, so `θ_T ≡ 0`. -/
theorem percolationProb_eq_zero_of_isFinite (hT : T.IsFinite) (p : I) :
    T.percolationProb p = 0 := by
  have : {ω : Set (List ℕ) | (T.rootCluster ω).Infinite} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦ hω (hT.finite_rootCluster ω)
  rw [percolationProb_def, this, measureReal_empty]

/-- On an infinite tree, at `p = 1` the open cluster is the whole tree, so `θ_T(1) = 1`. -/
theorem percolationProb_one_of_not_isFinite (hT : ¬T.IsFinite) : T.percolationProb 1 = 1 := by
  have : {x : List ℕ | T.IsVertex x ∧ x ≠ []} ∈ {ω | (T.rootCluster ω).Infinite} := by
    rw [Set.mem_ofPred_eq, rootCluster_setOf_isVertex, ← Set.not_finite, ← isFinite_iff]
    exact hT
  rw [percolationProb_def, percolationLaw_one, measureReal_def,
    Measure.dirac_apply_of_mem this, ENNReal.toReal_one]

/-- `θ_T(p)` is the probability that the tree of open edges is infinite, when the configuration is a
Bernoulli random set of any words that include the non-root vertices of `T`. So one random set, for
instance of all words, serves every tree at once. -/
theorem percolationProb_eq_setBernoulli_real_keptTree {u : Set (List ℕ)}
    (hu : {x | T.IsVertex x ∧ x ≠ []} ⊆ u) (p : I) :
    T.percolationProb p = setBer(u, p).real {ω | ¬(T.keptTree ω).IsFinite} := by
  have hinter : Measurable fun ω : Set (List ℕ) ↦ ω ∩ {x | T.IsVertex x ∧ x ≠ []} :=
    measurable_id'.inter measurable_const
  simp only [isFinite_keptTree_iff_finite_rootCluster, Set.not_finite]
  rw [percolationProb_def, percolationLaw_def, ← Set.inter_eq_right.2 hu, ← map_inter_setBernoulli,
    map_measureReal_apply hinter T.measurableSet_setOf_infinite_rootCluster]
  simp

/-- The percolation probability `θ_T(p)` is a measurable function of the tree `T`. -/
@[fun_prop] theorem measurable_percolationProb (p : I) :
    Measurable fun T : LocallyFiniteTree ↦ T.percolationProb p := by
  simp only [percolationProb_eq_setBernoulli_real_keptTree (Set.subset_univ _), measureReal_def]
  exact (measurable_measure_prodMk_left
    (measurable_keptTree measurableSet_setOf_isFinite.compl)).ennreal_toReal

/-- **First-moment bound.** For every cutset `C`, `θ_T(p) ≤ ∑_{x ∈ C} p ^ |x|`: an infinite open
cluster contains a vertex of `C`, and each vertex `x` of `C` is in the open cluster with
probability `p ^ |x|`. -/
theorem ofReal_percolationProb_le_tsum (p : I) {C : Set (List ℕ)} (hC : T.IsCutset C) :
    ENNReal.ofReal (T.percolationProb p) ≤
      ∑' x : C, (toNNReal p : ℝ≥0∞) ^ (x : List ℕ).length := by
  have hsub : {ω : Set (List ℕ) | (T.rootCluster ω).Infinite} ⊆
      ⋃ x : C, {ω | (x : List ℕ) ∈ T.rootCluster ω} := by
    intro ω hω
    obtain ⟨x, hxC, hx⟩ := hC.exists_mem_rootCluster hω
    exact Set.mem_iUnion.2 ⟨⟨x, hxC⟩, hx⟩
  rw [percolationProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (measure_mono hsub).trans <| (measure_iUnion_le _).trans <|
    tsum_le_tsum fun x ↦ ?_
  rw [percolationLaw_setOf_mem_rootCluster p (hC.isVertex x.property)]

/-! ### The critical probability -/

variable (T) in
/-- The critical probability `p_c(T)`: the supremum of the parameters `p ∈ [0, 1]` with
`θ_T(p) = 0`. -/
noncomputable def criticalProb : ℝ :=
  criticalParam T.percolationProb

variable (T) in
theorem criticalProb_def :
    T.criticalProb = sSup (Subtype.val '' {p : I | T.percolationProb p = 0}) :=
  criticalParam_def _

/-- Every parameter with `θ_T(p) = 0` is at most `p_c(T)`. -/
theorem le_criticalProb {p : I} (hp : T.percolationProb p = 0) : (p : ℝ) ≤ T.criticalProb :=
  le_criticalParam hp

/-- `p_c(T)` is at most every bound on the parameters with `θ_T(p) = 0`. -/
theorem criticalProb_le {a : ℝ} (h : ∀ p : I, T.percolationProb p = 0 → (p : ℝ) ≤ a) :
    T.criticalProb ≤ a :=
  criticalParam_le T.percolationProb_zero h

variable (T) in
/-- The critical probability is nonnegative. -/
theorem criticalProb_nonneg : 0 ≤ T.criticalProb :=
  criticalParam_nonneg _

variable (T) in
/-- The critical probability is at most one. -/
theorem criticalProb_le_one : T.criticalProb ≤ 1 :=
  criticalParam_le_one _

/-- Below the critical probability the open cluster of the root is almost surely finite: if
`p < p_c(T)` then `θ_T(p) = 0`. -/
theorem percolationProb_eq_zero_of_lt_criticalProb {p : I} (hp : (p : ℝ) < T.criticalProb) :
    T.percolationProb p = 0 :=
  eq_zero_of_lt_criticalParam T.percolationProb_mono T.percolationProb_zero hp

/-- Above the critical probability the open cluster of the root is infinite with positive
probability: if `p_c(T) < p` then `0 < θ_T(p)`. -/
theorem percolationProb_pos_of_criticalProb_lt {p : I} (hp : T.criticalProb < p) :
    0 < T.percolationProb p :=
  pos_of_criticalParam_lt T.percolationProb_mono T.percolationProb_zero hp

/-- On a finite tree `θ_T` vanishes identically, so `p_c(T) = 1`. -/
theorem criticalProb_eq_one_of_isFinite (hT : T.IsFinite) : T.criticalProb = 1 :=
  T.criticalProb_le_one.antisymm <| by
    simpa using le_criticalProb (percolationProb_eq_zero_of_isFinite hT 1)

variable (T) in
/-- **First-moment bound, infimum form.** `θ_T(p)` is at most the infimum over all cutsets `C` of
`∑_{x ∈ C} p ^ |x|`. The branching number is defined by the positivity of such infima. -/
theorem ofReal_percolationProb_le_cutset (p : I) :
    ENNReal.ofReal (T.percolationProb p) ≤
      ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
        ∑' x : C, ENNReal.ofReal p ^ (x : List ℕ).length :=
  le_iInf₂ fun _ hC ↦ by
    simpa only [← ENNReal.ofReal_coe_nnreal, coe_toNNReal] using ofReal_percolationProb_le_tsum p hC

end TauCeti.LocallyFiniteTree
