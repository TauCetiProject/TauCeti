/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.Tree.Basic
public import TauCeti.Combinatorics.Tree.Cutset
import TauCeti.Data.List.Infix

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
    T.percolationLaw p {ω | x ∈ T.rootCluster ω} = (toNNReal p : ℝ≥0∞) ^ x.length := by
  simp only [mem_rootCluster_iff_coe_image_take_subset, hx, true_and]
  rw [percolationLaw_def, setBernoulli_setOf_subset p hx.coe_image_take_subset,
    List.card_image_take_Icc]

/-- A vertex at depth `n` is connected to the root with probability `p ^ n`. -/
theorem percolationLaw_real_mem_rootCluster (p : I) {x : List ℕ} (hx : T.IsVertex x) :
    (T.percolationLaw p).real {ω | x ∈ T.rootCluster ω} = (p : ℝ) ^ x.length := by
  simp [measureReal_def, percolationLaw_mem_rootCluster p hx]

/-- Every infinite root cluster meets every cutset. -/
theorem IsCutset.exists_mem_rootCluster {C : Set (List ℕ)} (hC : T.IsCutset C)
    {ω : Set (List ℕ)} (hω : (T.rootCluster ω).Infinite) :
    ∃ x ∈ C, x ∈ T.rootCluster ω := by
  obtain ⟨r, hr, hrU⟩ := T.exists_isRay_forall_mem (fun _ hx ↦ rootCluster_subset hx)
    (fun _ _ h hy ↦ mem_rootCluster_of_prefix h hy) hω
  obtain ⟨n, hn⟩ := hC.exists_apply_mem hr
  exact ⟨r n, hn, hrU n⟩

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
  refine tsum_le_tsum fun x ↦ ?_
  rw [percolationLaw_mem_rootCluster p (hC.isVertex x.property), ← ENNReal.ofReal_coe_nnreal,
    unitInterval.coe_toNNReal]

end TauCeti.LocallyFiniteTree
