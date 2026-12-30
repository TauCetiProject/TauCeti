/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.OffsetReach

/-!
# The homology of a set of positive reach from the offsets of a sample

Let `K` be a subset of a proper real seminormed space, such as `ℝⁿ`, and let `P` be a set at
Hausdorff distance at most `ε` from `K`, for instance a finite sample of points. The offsets of `P`
may have homology that `K` does not have. Below the reach of `K` such classes do not persist: the
rank of `H_p(P^s) → H_p(P^t)` is the rank of `H_p(K)` when `ε ≤ s`, `s + 2ε ≤ t` and `t + ε` is
below the reach. The reason is that the offsets are nested,

`K^{s-ε} ⊆ P^s ⊆ K^{s+ε} ⊆ P^t ⊆ K^{t+ε}`,

and that the inclusions between the offsets of `K` induce isomorphisms in homology
(S. Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, AMS Mathematical
Surveys and Monographs 209, 2015, Chapter 4, Theorem 4.4, p. 75, has the version for the weak
feature size).

## Main results

* `TauCeti.rankInv_offsetModule_of_lt_reach`: for `0 ≤ a ≤ b` with `b` below the reach of `K`, the
  rank of `H_p(K^a) → H_p(K^b)` is the rank of `H_p(K)`.
* `TauCeti.rankInv_offsetModule_eq_of_hausdorffEDist_le`: the rank of `H_p(P^s) → H_p(P^t)` is the
  rank of `H_p(K)`, for `K` and `P` at Hausdorff distance at most `ε`.

The corresponding statement for the weak feature size is formulated in B. Braams, `lean-CKSD`,
<https://github.com/bjbraams/lean-CKSD>, file `CKSD/Geometry/Persistence/TopologicalInference.lean`
(`nonempty_range_offsetHomology_equiv_of_weakFeatureSize`), without a proof.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Set
open scoped NNReal

namespace TauCeti

variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {K P : Set E}
  (R : Type) [Ring R]

/-- **The rank invariant of offsets below the reach.** For `0 ≤ a ≤ b` with `b` below the reach of
`K`, the rank of `H_p(K^a) → H_p(K^b)` is the rank of `H_p(K)`, for any coefficient ring. -/
theorem rankInv_offsetModule_of_lt_reach {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ENNReal.ofReal b < reach K) (p : ℕ) :
    rankInv (offsetModule R K p) a b = Cardinal.toENat (Module.rank R
      (((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of K))) := by
  have hiso := isIso_offsetModule_map_of_lt_reach R ha hab hb p
  have hKa : K ⊆ {x | infDist x K ≤ a} :=
    subset_ofPred.2 fun _ hx ↦ (infDist_zero_of_mem hx).trans_le ha
  have hisoK := isIso_singularHomology_map_inclusion_offset_of_lt_reach R hKa
    ((ENNReal.ofReal_le_ofReal hab).trans_lt hb) p
  rw [rankInv_eq_rank_obj_left _ hab (ConcreteCategory.bijective_of_isIso _).1,
    offsetModule_eq_sublevelModule, sublevelModule_obj]
  exact congrArg _ (asIso (((singularHomologyFunctor (ModuleCat.{0} R) p).obj
    (ModuleCat.of R R)).map (TopCat.ofHom
      (ContinuousMap.inclusion hKa)))).toLinearEquiv.rank_eq.symm

/-- **Offsets of a sample below the reach.** Let `K` and `P` have Hausdorff distance at most `ε`,
and let `ε ≤ s`, `s + 2ε ≤ t`, with `t + ε` below the reach of `K`. Then the rank of
`H_p(P^s) → H_p(P^t)` is the rank of `H_p(K)`, for any coefficient ring. Neither compactness of `K`
nor finiteness of `P` is needed. -/
theorem rankInv_offsetModule_eq_of_hausdorffEDist_le {ε : ℝ≥0} (h : hausdorffEDist K P ≤ ε)
    {s t : ℝ} (hs : ε ≤ s) (hst : s + 2 * ε ≤ t) (ht : ENNReal.ofReal (t + ε) < reach K)
    (p : ℕ) :
    rankInv (offsetModule R P p) s t = Cardinal.toENat (Module.rank R
      (((singularHomologyFunctor (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).obj
        (TopCat.of K))) := by
  have hε := ε.coe_nonneg
  have hI : IsInterleaved (offsetModule R K p) (offsetModule R P p) ε :=
    (isInterleaved_offsetModule R (h.trans_lt ENNReal.coe_lt_top).ne p).mono
      (Real.toNNReal_le_iff_le_coe.2 (ENNReal.toReal_le_coe_of_le_coe h))
  refine le_antisymm ?_ ?_
  · -- `H(P^s) → H(P^t)` factors through `H(K^{s+ε}) → H(K^{t-ε})`.
    have h1 := hI.symm.rankInv_le (s := s + ε) (t := t - ε) (by linarith)
    rw [add_sub_cancel_right, sub_add_cancel] at h1
    exact h1.trans_eq (rankInv_offsetModule_of_lt_reach R (by linarith) (by linarith)
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt ht) p)
  · -- `H(K^{s-ε}) → H(K^{t+ε})` factors through `H(P^s) → H(P^t)`.
    rw [← rankInv_offsetModule_of_lt_reach R (sub_nonneg.2 hs) (by linarith) ht p]
    exact hI.rankInv_le (by linarith)

end TauCeti
