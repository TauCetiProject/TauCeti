/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.GroupTheory.Coset.Basic

/-!
# Coset sums for isometric actions on ultrametric groups

Let a group `G` act on an ultrametric additive group `M` by norm-preserving maps, and let `U` be a
subgroup of finite index. The sum of the translates `c • x` over coset representatives `c` of `U`
replaces the norm element for a vector `x` that is only almost fixed by `U`. This file shows that
such a sum is almost fixed by all of `G`, with the same bound
(`IsUltrametricDist.norm_smul_sum_out_sub_lt`).

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 21.17.
-/

public section

namespace IsUltrametricDist

variable {G M : Type*} [Group G] [SeminormedAddCommGroup M] [IsUltrametricDist M]
  [DistribMulAction G M]

/-- Let `G` act on `M` by norm-preserving maps. If every element of a subgroup `U` of finite index
moves `x` by less than `δ`, then every element of `G` moves the sum of `c • x` over the chosen
representatives `c` of the cosets of `U` by less than `δ`. -/
theorem norm_smul_sum_out_sub_lt {U : Subgroup G} [Fintype (G ⧸ U)] {x : M} {δ : ℝ}
    (hnorm : ∀ (g : G) (y : M), ‖g • y‖ = ‖y‖) (hU : ∀ u ∈ U, ‖u • x - x‖ < δ) (h : G) :
    ‖h • ∑ c : G ⧸ U, c.out • x - ∑ c : G ⧸ U, c.out • x‖ < δ := by
  have hperm : ∑ c : G ⧸ U, (h • c).out • x = ∑ c : G ⧸ U, c.out • x :=
    Equiv.sum_comp (MulAction.toPerm h) fun c : G ⧸ U ↦ c.out • x
  have hsum : h • ∑ c : G ⧸ U, c.out • x - ∑ c : G ⧸ U, c.out • x =
      ∑ c : G ⧸ U, (h • c.out • x - (h • c).out • x) := by
    rw [Finset.sum_sub_distrib, hperm, Finset.smul_sum]
  obtain ⟨c, -, hc⟩ := exists_norm_finsetSum_le_of_nonempty
    Finset.univ_nonempty fun c : G ⧸ U ↦ h • c.out • x - (h • c).out • x
  rw [hsum]
  refine hc.trans_lt ?_
  rw [smul_smul, ← QuotientGroup.out_mul_outCocycle, mul_smul, ← smul_sub, hnorm]
  exact hU _ (QuotientGroup.outCocycle h c).property

end IsUltrametricDist
