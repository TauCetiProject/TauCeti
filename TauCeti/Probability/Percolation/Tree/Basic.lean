/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.LocallyFinite
public import TauCeti.Probability.Distributions.SetBernoulli
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Bernoulli bond percolation on locally finite trees

A non-root vertex represents the edge joining it to its parent. Under `T.percolationLaw p`,
these edges are open independently with probability `p`. The root cluster consists of the
vertices whose non-root prefixes are all open, and `T.percolationProb p` is the probability
that this cluster is infinite.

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
    have hfin : {x | x ∈ T.rootCluster ω ∧ x.length ≤ n}.Finite :=
      (T.finite_setOf_isVertex_length_le n).subset fun x hx ↦
        ⟨rootCluster_subset hx.1, hx.2⟩
    obtain ⟨x, hx, hxn⟩ := (hinf.sdiff hfin).nonempty
    have hn : n ≤ x.length := by
      by_contra h
      exact hxn ⟨hx, by omega⟩
    exact ⟨x.take n, mem_rootCluster_of_prefix (List.take_prefix n x) hx, by simp [hn]⟩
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
    MeasurableSet {ω | (T.rootCluster ω).Infinite} := by
  simpa only [Set.preimage, Function.comp_apply, Set.mem_singleton_iff,
    Set.encard_eq_top_iff] using
    (measurable_encard.comp T.measurable_rootCluster) (measurableSet_singleton ⊤)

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
  have hmeas (u : Set (List ℕ)) :
      Measurable (fun U : List ℕ → I ↦ {x | x ∈ u ∧ U x < p}) :=
    measurable_set_iff.2 fun x ↦ measurable_const.and
      ((measurable_pi_apply x).lt measurable_const)
  rw [percolationLaw_def, percolationLaw_def,
    ← map_infinitePi_volume_eq_setBernoulli, ← map_infinitePi_volume_eq_setBernoulli,
    Measure.map_apply (hmeas _) (T.measurableSet_reachLevel n),
    Measure.map_apply (hmeas _) (S.measurableSet_reachLevel n)]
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
