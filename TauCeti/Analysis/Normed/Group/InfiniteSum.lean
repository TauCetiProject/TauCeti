/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Bounds and blocks for infinite sums

Every unconditionally summable family has uniformly bounded finite subsums
(`CauchySeq.exists_norm_sum_le`), without a completeness assumption. This supplies pointwise
boundedness when applying the uniform boundedness principle to finite projection sums.

If a family `u` in a seminormed group has at most one nonzero term, then every finite partial sum
is either the whole sum or zero, so it differs from `∑' i, u i` by at most `‖∑' i, u i‖ₑ`
(`Set.Subsingleton.enorm_sum_sub_tsum_le`). Such a uniform bound on the partial sums is what
dominated convergence needs to pass from pointwise to `Lᵖ` convergence of a sum of functions with
pairwise disjoint supports.

For families `f` and `y` in seminormed groups with `∑ i, ‖f i‖ * ‖y i‖` summable, the extended sum
`∑' i, ‖f i‖ₑ * ‖y i‖ₑ` is the extended real `ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖)`
(`TauCeti.tsum_enorm_mul_enorm_eq_ofReal`).

For an absolutely summable sequence `r`, the sum of any injective subfamily `l ↦ r (φ l)` indexed
at or beyond `N` is bounded in norm by the tail `∑' k, ‖r (k + N)‖`
(`TauCeti.norm_tsum_comp_le_tsum_norm_add`).

A family whose finite partial sums are not Cauchy, for instance a non-summable family in a complete
space, has pairwise disjoint finite blocks whose sums all have norm at least some fixed `ε > 0`
(`TauCeti.exists_pairwise_disjoint_le_norm_sum_of_not_cauchySeq`). Each block is chosen disjoint
from the union of the previous ones, through Mathlib's `exists_seq_of_forall_finset_exists'`.

When deleting terms from finite sums cannot increase their norms, ordered convergence to a
specified limit is equivalent to unconditional convergence
(`TauCeti.hasSum_iff_tendsto_nat_of_norm_sum_mono`), even in an incomplete group.
-/

public section

/-- A family with Cauchy finite partial sums has uniformly bounded finite subsums. -/
theorem CauchySeq.exists_norm_sum_le {ι E : Type*} [SeminormedAddCommGroup E] {f : ι → E}
    (hf : CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, f i) :
    ∃ C : ℝ, ∀ s : Finset ι, ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.1 hf 1 zero_lt_one
  refine ⟨(∑ i ∈ s, ‖f i‖) + 1, fun t ↦ ?_⟩
  have hsplit : ∑ i ∈ t, f i = ∑ i ∈ t ∩ s, f i + ∑ i ∈ t \ s, f i :=
    (Finset.sum_inter_add_sum_sdiff t s f).symm
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)) (hs _ Finset.sdiff_disjoint).le)

/-- If a family has at most one nonzero term, each finite partial sum differs from the sum by at
most the extended norm of the sum. -/
theorem Set.Subsingleton.enorm_sum_sub_tsum_le {κ E : Type*} [SeminormedAddCommGroup E]
    {u : κ → E} (hu : (Function.support u).Subsingleton) (s : Finset κ) :
    ‖∑ i ∈ s, u i - ∑' i, u i‖ₑ ≤ ‖∑' i, u i‖ₑ := by
  classical
  rcases hu.eq_empty_or_singleton with h | ⟨i, h⟩
  · simp [Function.support_eq_empty_iff.1 h]
  have hi : ∀ j ≠ i, u j = 0 := Function.support_subset_iff'.1 h.subset
  rw [tsum_eq_single i hi, Finset.sum_eq_ite i fun j _ => hi j]
  split_ifs <;> simp

namespace TauCeti

/-- If deleting terms from a finite sum cannot increase its norm, ordered convergence to a
specified limit is equivalent to unconditional convergence. The ambient group need not be
complete. -/
theorem hasSum_iff_tendsto_nat_of_norm_sum_mono {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} {a : E}
    (hmono : Monotone fun s : Finset ℕ ↦ ‖∑ i ∈ s, f i‖) :
    HasSum f a ↔ Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i)
      Filter.atTop (nhds a) := by
  classical
  refine ⟨HasSum.tendsto_sum_nat, fun h ↦ ?_⟩
  refine tendsto_nhds_of_cauchySeq_of_subseq
    (u := fun s : Finset ℕ ↦ ∑ i ∈ s, f i) ?_ Filter.tendsto_finset_range h
  refine cauchySeq_finset_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h.cauchySeq ε hε
  refine ⟨Finset.range N, fun t ht ↦ ?_⟩
  let n := max N (t.sup id + 1)
  have hNn : N ≤ n := le_max_left _ _
  have htn : t ⊆ Finset.range n :=
    t.subset_range_sup_succ.trans (Finset.range_mono (le_max_right _ _))
  have hsub : t ⊆ Finset.range n \ Finset.range N :=
    Finset.subset_sdiff.2 ⟨htn, ht⟩
  calc
    ‖∑ i ∈ t, f i‖ ≤ ‖∑ i ∈ Finset.range n \ Finset.range N, f i‖ := hmono hsub
    _ = dist (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range N, f i) := by
      rw [Finset.sum_sdiff_eq_sub (Finset.range_mono hNn), dist_eq_norm]
    _ < ε := hN n hNn

/-- If `∑ i, ‖f i‖ * ‖y i‖` is summable, the extended sum `∑' i, ‖f i‖ₑ * ‖y i‖ₑ` is its real sum
viewed as an extended real. -/
theorem tsum_enorm_mul_enorm_eq_ofReal {ι G H : Type*} [SeminormedAddGroup G]
    [SeminormedAddGroup H] {f : ι → G} {y : ι → H}
    (hfy : Summable fun i ↦ ‖f i‖ * ‖y i‖) :
    ∑' i, ‖f i‖ₑ * ‖y i‖ₑ = ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖) := by
  simp [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hfy, ENNReal.ofReal_mul]

/-- The sum of an injective subfamily of an absolutely summable sequence, indexed at or beyond `N`,
is bounded in norm by the tail of the sequence from `N` on. -/
theorem norm_tsum_comp_le_tsum_norm_add {E : Type*} [SeminormedAddCommGroup E] {r : ℕ → E}
    (hr : Summable fun k ↦ ‖r k‖) {φ : ℕ → ℕ} (hφ : Function.Injective φ) {N : ℕ}
    (hN : ∀ l, N ≤ φ l) :
    ‖∑' l, r (φ l)‖ ≤ ∑' k, ‖r (k + N)‖ := by
  have hrφ : Summable fun l ↦ ‖r (φ l)‖ := hr.comp_injective hφ
  have hinj : Function.Injective fun l ↦ φ l - N := fun l l' h ↦
    hφ (by have := hN l; have := hN l'; simp only at h; omega)
  refine (norm_tsum_le_tsum_norm hrφ).trans (hrφ.tsum_le_tsum_of_inj _ hinj
    (fun _ _ ↦ norm_nonneg _) (fun l ↦ by rw [Nat.sub_add_cancel (hN l)]) ?_)
  exact (summable_nat_add_iff (f := fun k ↦ ‖r k‖) N).2 hr

open Function in
/-- A family whose finite partial sums are not Cauchy has pairwise disjoint finite blocks whose
sums all have norm at least some fixed `ε > 0`. -/
theorem exists_pairwise_disjoint_le_norm_sum_of_not_cauchySeq {ι E : Type*}
    [SeminormedAddCommGroup E] {x : ι → E} (hx : ¬CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, x i) :
    ∃ ε > 0, ∃ t : ℕ → Finset ι, Pairwise (Disjoint on t) ∧ ∀ k, ε ≤ ‖∑ i ∈ t k, x i‖ := by
  classical
  rw [cauchySeq_finset_iff_vanishing_norm] at hx
  push Not at hx
  obtain ⟨ε, hε, hT⟩ := hx
  -- Each new block avoids the union of the finitely many blocks chosen before it.
  obtain ⟨t, htε, ht⟩ := exists_seq_of_forall_finset_exists'
    (fun t : Finset ι ↦ ε ≤ ‖∑ i ∈ t, x i‖) Disjoint fun s _ ↦ by
      obtain ⟨t, hts, htε⟩ := hT (s.biUnion id)
      exact ⟨t, htε, (Finset.disjoint_biUnion_left s id t).1 hts.symm⟩
  exact ⟨ε, hε, t, ht, htε⟩

end TauCeti
