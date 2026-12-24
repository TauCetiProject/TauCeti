/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Tree.Basic
public import TauCeti.Combinatorics.Tree.Cutset

/-!
# The first-moment cutset bound for tree percolation

The probability that a vertex belongs to the root cluster is `p` raised to its depth: its
distinct non-root prefixes must all be open. An infinite root cluster meets every cutset, so
the union bound gives `θ_T(p) ≤ ∑_{x ∈ C} p ^ |x|` for every cutset `C`. Taking the infimum
is the first-moment estimate used to rule out percolation below the inverse branching number.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.8 and (5.6).
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree}

/-- A vertex at depth `n` is connected to the root with probability `p ^ n`. -/
theorem percolationLaw_mem_rootCluster (p : I) {x : List ℕ} (hx : T.IsVertex x) :
    T.percolationLaw p {ω | x ∈ T.rootCluster ω} =
      ENNReal.ofReal p ^ x.length := by
  classical
  let F := (Finset.Icc 1 x.length).image (fun k ↦ x.take k)
  have hF : (F : Set (List ℕ)) ⊆ {y | T.IsVertex y ∧ y ≠ []} := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    exact ⟨IsVertex.of_prefix (List.take_prefix k x) hx,
      List.length_pos_iff.1 (by simp [hk2]; omega)⟩
  have hcard : F.card = x.length := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.1 ha
      have hb' := Finset.mem_Icc.1 hb
      have := congrArg List.length hab
      simp only [List.length_take] at this
      omega
  have hevent : {ω | x ∈ T.rootCluster ω} = {ω | (F : Set (List ℕ)) ⊆ ω} := by
    ext ω
    simp only [mem_rootCluster_iff, hx, true_and, Set.mem_ofPred_eq, Set.subset_def,
      Finset.mem_coe, F, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro h y hy
      obtain ⟨k, hk, rfl⟩ := hy
      exact h k hk.1 hk.2
    · intro h k hk1 hk2
      exact h _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
  rw [hevent, percolationLaw_def, setBernoulli_setOf_subset p hF, hcard]
  rw [← unitInterval.coe_toNNReal p, ENNReal.ofReal_coe_nnreal]

/-- Every infinite root cluster meets every cutset. -/
theorem IsCutset.exists_mem_rootCluster {C : Set (List ℕ)} (hC : T.IsCutset C)
    {ω : Set (List ℕ)} (hω : (T.rootCluster ω).Infinite) :
    ∃ x ∈ C, x ∈ T.rootCluster ω := by
  obtain ⟨N, hN⟩ := hC.exists_level
  obtain ⟨y, hy, hyl⟩ := (T.infinite_rootCluster_iff ω).1 hω N
  obtain ⟨k, _, _, hkC⟩ := hN y (rootCluster_subset hy) hyl
  exact ⟨y.take k, hkC, mem_rootCluster_of_prefix (List.take_prefix k y) hy⟩

/-- **First-moment cutset bound**: the percolation probability is bounded by the infimum of
the sums of `p ^ |x|` over cutsets. -/
theorem ofReal_percolationProb_le_cutset (T : LocallyFiniteTree) (p : I) :
    ENNReal.ofReal (T.percolationProb p) ≤
      ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
        ∑' x : C, ENNReal.ofReal p ^ (x : List ℕ).length := by
  rw [percolationProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine le_iInf₂ fun C hC ↦ ?_
  have hsub : {ω | (T.rootCluster ω).Infinite} ⊆
      ⋃ x : C, {ω | (x : List ℕ) ∈ T.rootCluster ω} := by
    intro ω hω
    obtain ⟨x, hxC, hxω⟩ := hC.exists_mem_rootCluster hω
    exact Set.mem_iUnion.2 ⟨⟨x, hxC⟩, hxω⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  exact tsum_le_tsum fun x ↦ (percolationLaw_mem_rootCluster p (hC.isVertex x.property)).le

end TauCeti.LocallyFiniteTree
