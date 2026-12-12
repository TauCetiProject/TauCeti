/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Nonreflexivity and separated convex hulls

A real or complex Banach space is nonreflexive exactly when it has a sequence in the closed
unit ball whose initial and tail convex hulls stay a fixed positive distance apart at every
cut. Convex hulls use real coefficients, including in complex spaces. These sequences give
binary trees with uniformly separated child averages, the geometric obstruction used in
martingale proofs of reflexivity.

The forward implication uses the exact triangular arrays of
`TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual`: the functional
after each cut vanishes on the initial hull and is constant on the tail hull. For the converse,
Mazur's lemma puts convex combinations from two separated blocks arbitrarily close to any
putative weak subsequential limit. Thus a separated-hull sequence has no weakly convergent
subsequence, even without completeness or boundedness.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 302–307.
* R. E. Megginson, *An Introduction to Banach Space Theory*, §§2.5–2.9.
-/

public section

open Filter Function Metric NormedSpace Set Topology

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- A sequence whose initial and tail real convex hulls are uniformly separated has no
weakly convergent subsequence. Neither boundedness nor completeness is needed. -/
theorem not_tendsto_subseq_toWeakSpace_of_separated_convexHulls {δ : ℝ} (hδ : 0 < δ)
    {x : ℕ → E}
    (hsep : ∀ k a, a ∈ convexHull ℝ (x '' Iic k) →
      ∀ b, b ∈ convexHull ℝ (x '' Ioi k) → δ ≤ dist a b)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (z : E) :
    ¬ Tendsto (fun n ↦ toWeakSpace 𝕜 E (x (σ n))) atTop (𝓝 (toWeakSpace 𝕜 E z)) := by
  let : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  intro hlim
  obtain ⟨s, w, hw, hsum, ha⟩ := exists_sum_smul_mem_of_tendsto_weak hlim 0
    (ball_mem_nhds z (half_pos hδ))
  simp only [zero_add, mem_ball] at ha
  let k := s.sup σ
  have hfirst : (∑ i ∈ s, w i • x (σ i)) ∈ convexHull ℝ (x '' Iic k) := by
    apply (convex_convexHull ℝ _).sum_mem hw hsum
    intro i hi
    exact subset_convexHull ℝ _ ⟨σ i, mem_Iic.mpr (Finset.le_sup (f := σ) hi), rfl⟩
  obtain ⟨t, v, hv, htotal, hb⟩ := exists_sum_smul_mem_of_tendsto_weak hlim (k + 1)
    (ball_mem_nhds z (half_pos hδ))
  have htail : (∑ i ∈ t, v i • x (σ (k + 1 + i))) ∈ convexHull ℝ (x '' Ioi k) := by
    apply (convex_convexHull ℝ _).sum_mem hv htotal
    intro i _
    exact subset_convexHull ℝ _ ⟨σ (k + 1 + i), by
      have hki : k < k + 1 + i := by omega
      exact mem_Ioi.mpr (hki.trans_le (hσ.id_le _)), rfl⟩
  have hd := hsep k _ hfirst _ htail
  have htri := dist_triangle (∑ i ∈ s, w i • x (σ i)) z
    (∑ i ∈ t, v i • x (σ (k + 1 + i)))
  have hb' : dist z (∑ i ∈ t, v i • x (σ (k + 1 + i))) < δ / 2 := by
    simpa only [mem_ball, dist_comm] using hb
  exact (not_lt_of_ge hd) (htri.trans_lt (by linarith))

/-- A nonreflexive real or complex Banach space has a sequence in its closed unit ball
with uniformly separated initial and tail real convex hulls. -/
theorem exists_seq_separated_convexHulls_of_not_surjective_inclusionInDoubleDual
    [CompleteSpace E] (hE : ¬ Surjective (inclusionInDoubleDual 𝕜 E)) :
    ∃ (δ : ℝ) (x : ℕ → E), 0 < δ ∧ (∀ n, ‖x n‖ ≤ 1) ∧
      ∀ k a, a ∈ convexHull ℝ (x '' Iic k) →
        ∀ b, b ∈ convexHull ℝ (x '' Ioi k) → δ ≤ dist a b := by
  obtain ⟨δ, x, f, hδ, hx, hf, hdiag, hzero⟩ :=
    exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual hE
  refine ⟨δ, x, hδ, hx, fun k a ha b hb ↦ ?_⟩
  have hfirst : ∀ a ∈ convexHull ℝ (x '' Iic k), f (k + 1) a = 0 := by
    apply convexHull_min _ ((convex_singleton (0 : 𝕜)).linear_preimage
      ((f (k + 1)).restrictScalars ℝ).toLinearMap)
    rintro _ ⟨j, hj, rfl⟩
    exact hzero _ _ (Nat.lt_succ_of_le (mem_Iic.mp hj))
  have htail : ∀ b ∈ convexHull ℝ (x '' Ioi k), f (k + 1) b = (δ : 𝕜) := by
    apply convexHull_min _ ((convex_singleton (δ : 𝕜)).linear_preimage
      ((f (k + 1)).restrictScalars ℝ).toLinearMap)
    rintro _ ⟨j, hj, rfl⟩
    exact hdiag _ _ (Nat.succ_le_of_lt (mem_Ioi.mp hj))
  have hd := (f (k + 1)).le_opNorm (b - a)
  rw [map_sub, htail b hb, hfirst a ha, sub_zero, RCLike.norm_ofReal, abs_of_pos hδ] at hd
  calc
    δ ≤ ‖f (k + 1)‖ * ‖b - a‖ := hd
    _ ≤ ‖b - a‖ := mul_le_of_le_one_left (norm_nonneg _) (hf _)
    _ = dist a b := by rw [dist_eq_norm, norm_sub_rev]

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- A norm-bounded sequence with uniformly separated initial and tail real convex hulls
forces nonreflexivity. No completeness assumption is needed. -/
theorem not_surjective_inclusionInDoubleDual_of_seq_separated_convexHulls
    {δ : ℝ} (hδ : 0 < δ) {x : ℕ → E} (hx : ∃ C, ∀ n, ‖x n‖ ≤ C)
    (hsep : ∀ k a, a ∈ convexHull ℝ (x '' Iic k) →
      ∀ b, b ∈ convexHull ℝ (x '' Ioi k) → δ ≤ dist a b) :
    ¬ Surjective (inclusionInDoubleDual 𝕜 E) := by
  intro hE
  obtain ⟨C, hx⟩ := hx
  have hb : Bornology.IsBounded (range x) := isBounded_closedBall.subset
    (range_subset_iff.mpr fun n ↦ mem_closedBall_zero_iff.mpr (hx n))
  obtain ⟨z, σ, hσ, hlim⟩ := tendsto_subseq_toWeakSpace_of_isBounded hE hb
  exact not_tendsto_subseq_toWeakSpace_of_separated_convexHulls hδ hsep hσ z hlim

/-- **Separated convex hull criterion for nonreflexivity.** A real or complex Banach space
is nonreflexive exactly when its closed unit ball contains a sequence whose initial and tail
real convex hulls have a common positive lower bound on their distances. -/
theorem not_surjective_inclusionInDoubleDual_iff_exists_seq_separated_convexHulls
    [CompleteSpace E] :
    ¬ Surjective (inclusionInDoubleDual 𝕜 E) ↔
      ∃ (δ : ℝ) (x : ℕ → E), 0 < δ ∧ (∀ n, ‖x n‖ ≤ 1) ∧
        ∀ k a, a ∈ convexHull ℝ (x '' Iic k) →
          ∀ b, b ∈ convexHull ℝ (x '' Ioi k) → δ ≤ dist a b := by
  refine ⟨exists_seq_separated_convexHulls_of_not_surjective_inclusionInDoubleDual, ?_⟩
  rintro ⟨δ, x, hδ, hx, hsep⟩
  exact not_surjective_inclusionInDoubleDual_of_seq_separated_convexHulls hδ ⟨1, hx⟩ hsep

end TauCeti
