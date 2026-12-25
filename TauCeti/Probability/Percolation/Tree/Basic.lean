/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.LocallyFinite
public import TauCeti.Probability.Distributions.SetBernoulli
import TauCeti.Combinatorics.Tree.Cutset
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Bernoulli bond percolation on locally finite trees

A non-root vertex represents the edge joining it to its parent. Under `T.percolationLaw p`,
these edges are open independently with probability `p`. The root cluster consists of the
vertices whose non-root prefixes are all open, and `T.percolationProb p` is the probability
that this cluster is infinite.

A vertex lies in the root cluster exactly when the finite set of its nonempty prefixes is open.
Membership is computed along both constructors of words: appending a letter to a vertex asks for
one more open edge, and prepending one passes to the cluster of a subtree at a child of the root.

The cluster is prefix-closed and is infinite exactly when it reaches every generation.
Consequently the probabilities of reaching successive generations decrease to the percolation
probability. The monotone coupling of Bernoulli random sets makes this probability increasing
in the parameter. These facts allow finite-generation moment bounds to pass to infinity.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Chapter 5, especially (5.6).
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Filter

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree)

/-- Independent Bernoulli bond percolation, indexed by the non-root vertices of `T`. -/
noncomputable def percolationLaw (p : I) : Measure (Set (List ℕ)) :=
  setBer({x : List ℕ | T.IsVertex x ∧ x ≠ []}, p)

/-- Characterization of the percolation law as a Bernoulli random set. -/
theorem percolationLaw_def (p : I) :
    T.percolationLaw p = setBer({x : List ℕ | T.IsVertex x ∧ x ≠ []}, p) := (rfl)

instance (p : I) : IsProbabilityMeasure (T.percolationLaw p) := by
  rw [percolationLaw_def]
  infer_instance

/-- The root cluster: vertices connected to the root by open edges. -/
def rootCluster (ω : Set (List ℕ)) : Set (List ℕ) :=
  {x | T.IsVertex x ∧ ∀ k, 1 ≤ k → k ≤ x.length → x.take k ∈ ω}

variable {T} {ω ω' : Set (List ℕ)} {x y : List ℕ}

/-- Membership in the root cluster is determined by the non-root prefixes. -/
theorem mem_rootCluster_iff :
    x ∈ T.rootCluster ω ↔ T.IsVertex x ∧ ∀ k, 1 ≤ k → k ≤ x.length → x.take k ∈ ω :=
  (Iff.rfl)

/-- The root always belongs to its cluster. -/
@[simp] theorem nil_mem_rootCluster : [] ∈ T.rootCluster ω := by
  simp [mem_rootCluster_iff]

/-- Every vertex in the root cluster is a vertex of the underlying tree. -/
theorem rootCluster_subset : T.rootCluster ω ⊆ {x | T.IsVertex x} :=
  fun _ hx ↦ (mem_rootCluster_iff.1 hx).1

/-- An open connection to a vertex also connects each of its prefixes. -/
theorem mem_rootCluster_of_prefix (hxy : x <+: y) (hy : y ∈ T.rootCluster ω) :
    x ∈ T.rootCluster ω := by
  obtain ⟨hyT, hyω⟩ := mem_rootCluster_iff.1 hy
  refine mem_rootCluster_iff.2 ⟨IsVertex.of_prefix hxy hyT, fun k hk1 hkx ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hxy
  simpa only [List.take_append_of_le_length hkx] using
    hyω k hk1 (hkx.trans (by simp))

/-- A child belongs to the root cluster exactly when its parent does and the edge between them is
an open edge of the tree. -/
@[simp] theorem append_singleton_mem_rootCluster_iff {j : ℕ} :
    x ++ [j] ∈ T.rootCluster ω ↔
      x ∈ T.rootCluster ω ∧ T.IsVertex (x ++ [j]) ∧ x ++ [j] ∈ ω := by
  constructor
  · intro h
    obtain ⟨hT, hω⟩ := mem_rootCluster_iff.1 h
    exact ⟨mem_rootCluster_of_prefix (List.prefix_append x [j]) h, hT,
      by simpa only [List.take_length] using hω (x ++ [j]).length (by simp) le_rfl⟩
  · rintro ⟨hx, hT, hω⟩
    refine mem_rootCluster_iff.2 ⟨hT, fun k hk1 hk2 ↦ ?_⟩
    rcases hk2.lt_or_eq with hk | rfl
    · have hkx : k ≤ x.length := by simpa [Nat.lt_succ_iff] using hk
      rw [List.take_append_of_le_length hkx]
      exact (mem_rootCluster_iff.1 hx).2 k hk1 hkx
    · rwa [List.take_length]

/-- The part of the root cluster below the child `[j]` of the root is the root cluster of the
subtree at `[j]`, for the configuration read below `[j]`, when the edge to `[j]` is open. -/
theorem cons_mem_rootCluster_iff {j : ℕ} :
    j :: x ∈ T.rootCluster ω ↔
      T.IsVertex [j] ∧ [j] ∈ ω ∧ x ∈ (T.child j).rootCluster {y | j :: y ∈ ω} := by
  induction x using List.reverseRecOn with
  | nil => simpa using append_singleton_mem_rootCluster_iff (T := T) (ω := ω) (x := []) (j := j)
  | append_singleton x k ih =>
    rw [← List.cons_append, append_singleton_mem_rootCluster_iff, ih,
      append_singleton_mem_rootCluster_iff, List.cons_append, isVertex_cons (u := x ++ [k]),
      isVertex_singleton, Set.mem_ofPred_eq]
    tauto

/-- The nonempty prefixes of a vertex, which are the edges of the path joining it to the root, are
edges of the tree. -/
theorem IsVertex.coe_image_take_subset (hx : T.IsVertex x) :
    ((Finset.Icc 1 x.length).image x.take : Set (List ℕ)) ⊆ {y | T.IsVertex y ∧ y ≠ []} := by
  intro y hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  exact ⟨IsVertex.of_prefix (List.take_prefix k x) hx,
    List.length_pos_iff.1 (by simp [hk2]; omega)⟩

/-- A vertex belongs to the root cluster exactly when the finite set of its nonempty prefixes is
open. -/
theorem mem_rootCluster_iff_coe_image_take_subset :
    x ∈ T.rootCluster ω ↔
      T.IsVertex x ∧ ((Finset.Icc 1 x.length).image x.take : Set (List ℕ)) ⊆ ω := by
  simp [mem_rootCluster_iff, Set.subset_def]

/-- The root cluster depends only on which edges of the tree are open. -/
@[simp] theorem rootCluster_inter_setOf_isVertex_ne_nil :
    T.rootCluster (ω ∩ {x | T.IsVertex x ∧ x ≠ []}) = T.rootCluster ω := by
  ext x
  simp only [mem_rootCluster_iff_coe_image_take_subset, Set.subset_inter_iff]
  exact and_congr_right fun hx ↦ and_iff_left hx.coe_image_take_subset

/-- The root cluster grows when more edges are opened. -/
theorem rootCluster_mono (hω : ω ⊆ ω') : T.rootCluster ω ⊆ T.rootCluster ω' := by
  intro x hx
  obtain ⟨hxT, hxω⟩ := mem_rootCluster_iff.1 hx
  exact mem_rootCluster_iff.2 ⟨hxT, fun k hk1 hk2 ↦ hω (hxω k hk1 hk2)⟩

/-- With every edge closed the root cluster is a singleton. -/
@[simp] theorem rootCluster_empty : T.rootCluster ∅ = {[]} := by
  ext x
  simp only [mem_rootCluster_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hx⟩
    by_contra hx0
    exact hx x.length (List.length_pos_iff.2 hx0) le_rfl
  · rintro rfl
    exact mem_rootCluster_iff.1 nil_mem_rootCluster

/-- Opening all edges of the tree connects every vertex to the root. -/
@[simp] theorem rootCluster_setOf_isVertex_ne_nil :
    T.rootCluster {x | T.IsVertex x ∧ x ≠ []} = {x | T.IsVertex x} := by
  apply Set.Subset.antisymm rootCluster_subset
  intro x hx
  refine mem_rootCluster_iff.2 ⟨hx, fun k hk1 hk2 ↦ ?_⟩
  exact ⟨IsVertex.of_prefix (List.take_prefix k x) hx,
    List.length_pos_iff.1 (by simp [hk2]; omega)⟩

variable (T)

/-- The cluster is infinite exactly when it meets every generation. -/
theorem infinite_rootCluster_iff (ω : Set (List ℕ)) :
    (T.rootCluster ω).Infinite ↔ ∀ n, ∃ x ∈ T.rootCluster ω, x.length = n := by
  constructor
  · intro hinf n
    obtain ⟨r, hr, hrU⟩ := T.exists_isRay_forall_mem (fun _ hx ↦ rootCluster_subset hx)
      (fun _ _ h hy ↦ mem_rootCluster_of_prefix h hy) hinf
    exact ⟨r n, hrU n, hr.length_apply n⟩
  · intro h hfin
    obtain ⟨B, hB⟩ := (hfin.image List.length).bddAbove
    obtain ⟨x, hx, hxl⟩ := h (B + 1)
    have := hB ⟨x, hx, rfl⟩
    omega

/-- The root cluster depends measurably on the configuration. -/
@[fun_prop] theorem measurable_rootCluster : Measurable T.rootCluster := by
  refine measurable_set_iff.2 fun x ↦ ?_
  simp only [mem_rootCluster_iff]
  exact Measurable.and measurable_const <| Measurable.forall fun k ↦
    Measurable.imp measurable_const <| Measurable.imp measurable_const (measurable_set_mem _)

/-- Having an infinite root cluster is a measurable event. -/
theorem measurableSet_infinite_rootCluster :
    MeasurableSet {ω | (T.rootCluster ω).Infinite} :=
  MeasurableSet.setOfPred_infinite.preimage T.measurable_rootCluster

/-- Reaching a specified generation is a measurable event. -/
theorem measurableSet_reachLevel (n : ℕ) :
    MeasurableSet {ω | ∃ x ∈ T.rootCluster ω, x.length = n} := by
  have hset : {ω | ∃ x ∈ T.rootCluster ω, x.length = n} =
      ⋃ x : List ℕ, {ω | x ∈ T.rootCluster ω ∧ x.length = n} := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun x ↦ measurableSet_setOfPred.2 <|
    ((measurable_set_mem x).comp T.measurable_rootCluster).and measurable_const

/-- Reaching a later generation implies reaching every earlier generation. -/
theorem antitone_reachLevel :
    Antitone (fun n : ℕ ↦ {ω | ∃ x ∈ T.rootCluster ω, x.length = n}) := by
  intro m n hmn ω hω
  obtain ⟨x, hx, hxl⟩ := hω
  exact ⟨x.take m, mem_rootCluster_of_prefix (List.take_prefix m x) hx,
    by simp [hxl, hmn]⟩

/-- Trees with the same vertices through depth `n` have the same probability of reaching
generation `n`. -/
theorem percolationLaw_reachLevel_congr (S : LocallyFiniteTree) (n : ℕ)
    (hTS : ∀ x : List ℕ, x.length ≤ n → (T.IsVertex x ↔ S.IsVertex x)) (p : I) :
    T.percolationLaw p {ω | ∃ x ∈ T.rootCluster ω, x.length = n} =
      S.percolationLaw p {ω | ∃ x ∈ S.rootCluster ω, x.length = n} := by
  rw [percolationLaw_def, percolationLaw_def,
    ← map_infinitePi_volume_eq_setBernoulli, ← map_infinitePi_volume_eq_setBernoulli,
    Measure.map_apply (measurable_setOf_mem_and_lt _ p) (T.measurableSet_reachLevel n),
    Measure.map_apply (measurable_setOf_mem_and_lt _ p) (S.measurableSet_reachLevel n)]
  congr 1
  ext U
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  apply exists_congr
  intro x
  by_cases hx : x.length = n
  · simp only [hx, and_true, mem_rootCluster_iff, Set.mem_ofPred_eq]
    rw [hTS x hx.le]
    refine and_congr Iff.rfl (forall_congr' fun k ↦ ?_)
    refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    rw [hTS (x.take k) (by simp [List.length_take, hx])]
  · simp [hx]

/-- The probability that the open cluster of the root is infinite. -/
noncomputable def percolationProb (p : I) : ℝ :=
  (T.percolationLaw p).real {ω | (T.rootCluster ω).Infinite}

/-- Characterization of the percolation probability by the infinite-cluster event. -/
theorem percolationProb_def (p : I) :
    T.percolationProb p = (T.percolationLaw p).real {ω | (T.rootCluster ω).Infinite} := (rfl)

/-- Percolation probabilities are nonnegative. -/
theorem percolationProb_nonneg (p : I) : 0 ≤ T.percolationProb p := ENNReal.toReal_nonneg

/-- Percolation probabilities are at most one. -/
theorem percolationProb_le_one (p : I) : T.percolationProb p ≤ 1 := measureReal_le_one

/-- Increasing the edge-opening probability increases the percolation probability. -/
theorem percolationProb_mono : Monotone T.percolationProb := by
  intro p q hpq
  rw [percolationProb_def, percolationProb_def, measureReal_def, measureReal_def,
    percolationLaw_def, percolationLaw_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((stochasticLE_setBernoulli hpq).measure_le T.measurableSet_infinite_rootCluster
      (fun _ _ hω h ↦ h.mono (rootCluster_mono hω)))

/-- The probabilities of reaching successive generations decrease to the percolation
probability. -/
theorem antitone_tendsto_reachLevel (p : I) :
    Antitone (fun n : ℕ ↦ (T.percolationLaw p).real
        {ω | ∃ x ∈ T.rootCluster ω, x.length = n}) ∧
      Tendsto (fun n : ℕ ↦ (T.percolationLaw p).real
        {ω | ∃ x ∈ T.rootCluster ω, x.length = n}) atTop (nhds (T.percolationProb p)) := by
  have hinter : (⋂ n : ℕ, {ω | ∃ x ∈ T.rootCluster ω, x.length = n}) =
      {ω | (T.rootCluster ω).Infinite} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, T.infinite_rootCluster_iff]
  refine ⟨fun _ _ hmn ↦ measureReal_mono (T.antitone_reachLevel hmn), ?_⟩
  have h := tendsto_measure_iInter_atTop (μ := T.percolationLaw p)
    (fun n ↦ (T.measurableSet_reachLevel n).nullMeasurableSet) T.antitone_reachLevel
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- At parameter zero every edge is closed. -/
@[simp] theorem percolationLaw_zero : T.percolationLaw 0 = Measure.dirac ∅ := by
  rw [percolationLaw_def, setBernoulli_zero]

/-- At parameter one every edge of the tree is open. -/
@[simp] theorem percolationLaw_one :
    T.percolationLaw 1 = Measure.dirac {x | T.IsVertex x ∧ x ≠ []} := by
  rw [percolationLaw_def, setBernoulli_one]

/-- With every edge closed the root cluster is finite. -/
@[simp] theorem percolationProb_zero : T.percolationProb 0 = 0 := by
  simp [percolationProb_def, T.measurableSet_infinite_rootCluster, measureReal_def]

/-- An infinite tree percolates with probability one when every edge is open. -/
theorem percolationProb_one (hT : ¬T.IsFinite) : T.percolationProb 1 = 1 := by
  have h : ({x | T.IsVertex x} : Set (List ℕ)).Infinite := fun hfin ↦ hT (isFinite_iff.2 hfin)
  simp [percolationProb_def, T.measurableSet_infinite_rootCluster, measureReal_def, h]

/-- A finite tree has no infinite cluster, for any percolation parameter. -/
theorem percolationProb_eq_zero_of_isFinite (hT : T.IsFinite) (p : I) :
    T.percolationProb p = 0 := by
  have h : {ω | (T.rootCluster ω).Infinite} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro ω hω
    exact hω ((isFinite_iff.1 hT).subset rootCluster_subset)
  simp [percolationProb_def, h]

end TauCeti.LocallyFiniteTree
