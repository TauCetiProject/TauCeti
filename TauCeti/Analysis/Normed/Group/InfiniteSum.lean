/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bounds and blocks for infinite sums

Every unconditionally summable family has uniformly bounded finite subsums
(`CauchySeq.exists_norm_sum_le`), without a completeness assumption. This supplies pointwise
boundedness when applying the uniform boundedness principle to finite projection sums.

An integer-indexed sequence tending to zero along the cofinite filter vanishes at the start of
any arithmetic progression with nonzero step along which its norms are nondecreasing
(`TauCeti.eq_zero_of_tendsto_cofinite_of_norm_le_step`). It vanishes along an arithmetic-step
subsequence if each norm is bounded by a geometrically decaying multiple of a later norm
(`TauCeti.eq_zero_of_tendsto_cofinite_of_contracting_step`).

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

When each finite subsum of an interval is bounded in norm by a fixed multiple of the interval
sum, ordered convergence to a specified limit is equivalent to unconditional convergence
(`TauCeti.hasSum_iff_tendsto_nat_of_norm_sum_Ico_le`), even in an incomplete group.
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

/-- If every finite subsum of an interval is bounded in norm by a fixed multiple of the
interval sum, ordered convergence to a specified limit is equivalent to unconditional
convergence. The ambient group need not be complete. -/
theorem hasSum_iff_tendsto_nat_of_norm_sum_Ico_le {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} {a : E} {C : ℝ}
    (hbound : ∀ (s : Finset ℕ) (M N : ℕ), M ≤ N → s ⊆ Finset.Ico M N →
      ‖∑ i ∈ s, f i‖ ≤ C * ‖∑ i ∈ Finset.Ico M N, f i‖) :
    HasSum f a ↔ Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i)
      Filter.atTop (nhds a) := by
  classical
  refine ⟨HasSum.tendsto_sum_nat, fun h ↦ ?_⟩
  refine tendsto_nhds_of_cauchySeq_of_subseq
    (u := fun s : Finset ℕ ↦ ∑ i ∈ s, f i) ?_ Filter.tendsto_finset_range h
  refine cauchySeq_finset_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h.cauchySeq
    (ε / (|C| + 1)) (by positivity)
  refine ⟨Finset.range N, fun t ht ↦ ?_⟩
  let n := max N (t.sup id + 1)
  have hNn : N ≤ n := le_max_left _ _
  have hsub : t ⊆ Finset.Ico N n := by
    intro i hi
    have hiN : N ≤ i := by
      by_contra h
      exact Finset.disjoint_left.mp ht hi (Finset.mem_range.mpr (by omega))
    exact Finset.mem_Ico.mpr ⟨hiN,
      (Finset.mem_range.mp (t.subset_range_sup_succ hi)).trans_le (le_max_right _ _)⟩
  calc
    ‖∑ i ∈ t, f i‖ ≤ C * ‖∑ i ∈ Finset.Ico N n, f i‖ := hbound t N n hNn hsub
    _ ≤ |C| * ‖∑ i ∈ Finset.Ico N n, f i‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    _ = |C| * dist (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range N, f i) := by
      rw [Finset.sum_Ico_eq_sub _ hNn, dist_eq_norm]
    _ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left (hN n hNn).le (abs_nonneg C)
    _ < ε := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg C]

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

open Filter Topology in
/-- A sequence tending to zero along the cofinite filter vanishes at the start of an arithmetic
progression with nonzero step along which its norms are nondecreasing. -/
lemma eq_zero_of_tendsto_cofinite_of_norm_le_step {E : Type*} [NormedAddCommGroup E]
    {a : ℤ → E} (ha : Tendsto a cofinite (𝓝 0)) {n s : ℤ} (hs : s ≠ 0)
    (hle : ∀ k : ℕ, ‖a (n + (k : ℤ) * s)‖ ≤ ‖a (n + ((k : ℤ) + 1) * s)‖) : a n = 0 := by
  have hmono : Monotone (fun k : ℕ ↦ ‖a (n + (k : ℤ) * s)‖) :=
    monotone_nat_of_le_succ fun k ↦ by simpa only [Nat.cast_succ] using hle k
  have hinj : Function.Injective (fun k : ℕ ↦ n + (k : ℤ) * s) := fun _ _ hij ↦ by
    exact_mod_cast mul_right_cancel₀ hs (add_left_cancel hij)
  have hlim : Tendsto (fun k : ℕ ↦ ‖a (n + (k : ℤ) * s)‖) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact tendsto_norm_zero.comp (ha.comp hinj.tendsto_cofinite)
  have hnorm := hmono.ge_of_tendsto hlim 0
  exact norm_eq_zero.mp (le_antisymm (by simpa using hnorm) (norm_nonneg _))

open Filter Topology in
/-- A sequence tending to zero along the cofinite filter vanishes along an arithmetic-step
subsequence if each norm is bounded by the norm a step later times a geometrically decaying
factor. -/
lemma eq_zero_of_tendsto_cofinite_of_contracting_step {E : Type*} [NormedAddCommGroup E]
    {a : ℤ → E} (ha : Tendsto a cofinite (𝓝 0)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {C : ℝ} {d : ℕ} {s : ℤ} (hs : s ≠ 0) {f : ℕ → ℤ}
    (hf_step : ∀ k, f (k + d) = f k + s)
    (hbound : ∀ k, ‖a (f k)‖ ≤ (r ^ k * C) * ‖a (f (k + d))‖) : ∀ k, a (f k) = 0 := by
  have hd : 0 < d := by
    by_contra! h
    have hz : d = 0 := Nat.eq_zero_of_le_zero h
    exact hs (by simpa [hz, eq_comm] using hf_step 0)
  have hpow : Tendsto (fun k : ℕ ↦ r ^ k * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually (ge_mem_nhds zero_lt_one))
  have hf_iter (k j : ℕ) : f (k + j * d) = f k + (j : ℤ) * s := by
    simpa only [AddConstMap.coe_mk, Nat.nsmul_eq_mul, Int.nsmul_eq_mul] using
      AddConstMapClass.map_add_nsmul (⟨f, hf_step⟩ :
      AddConstMap ℕ ℤ d s) k j
  have htail k (hk : N ≤ k) : a (f k) = 0 :=
    eq_zero_of_tendsto_cofinite_of_norm_le_step ha hs fun j ↦ by
      have h1 := hbound (k + j * d)
      rw [hf_iter k j, show k + j * d + d = k + (j + 1) * d by ring, hf_iter k (j + 1)] at h1
      exact h1.trans <| (mul_le_mul_of_nonneg_right (hN _ (by omega)) (norm_nonneg _)).trans
        (one_mul _).le
  intro k; by_contra hne; generalize hm : N - k = m0
  induction m0 using Nat.strong_induction_on generalizing k with
  | _ _ ih =>
    by_cases hk : N ≤ k; · exact hne (htail k hk)
    exact ih (N - (k + d)) (by omega) (k + d) (fun hz ↦ hne <| norm_eq_zero.mp <| le_antisymm
      (by simpa [hz] using hbound k) (norm_nonneg _)) rfl

end TauCeti
