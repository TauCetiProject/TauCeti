/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Normed.Group.Basic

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

If at most `N` terms of a family are nonzero, then the squared norm of its sum is at most `N` times
the sum of the squared norms of the terms (`HasSum.eNorm_sq_le_of_encard_le`). This is the
Cauchy-Schwarz inequality, in the form that is used for sums of functions with bounded overlap.

For families `f` and `y` in seminormed groups with `∑ i, ‖f i‖ * ‖y i‖` summable, the extended sum
`∑' i, ‖f i‖ₑ * ‖y i‖ₑ` is the extended real `ENNReal.ofReal (∑' i, ‖f i‖ * ‖y i‖)`
(`TauCeti.tsum_enorm_mul_enorm_eq_ofReal`).

For an absolutely summable sequence `r`, the sum of any injective subfamily `l ↦ r (φ l)` indexed
at or beyond `N` is bounded in norm by the tail `∑' k, ‖r (k + N)‖`
(`TauCeti.norm_tsum_comp_le_tsum_norm_add`).

For real weights `w` and families `a`, `b` in a seminormed group, convergence of `∑ ‖a‖² w` and
`∑ ‖b‖² w` gives convergence of `∑ ‖a - b‖² w` (`Summable.norm_sub_sq_mul`).

Every term of a sequence is bounded in norm by the norm of its first term plus the sum of the
norms of its increments (`TauCeti.eNorm_le_add_tsum_eNorm_sub`).

If the norms of the functions `u i` are bounded on a set `K` by the terms `g i` of a summable real
series, then the series of suprema over `K` of these norms is summable
(`TauCeti.summable_iSup_norm_of_le`). This is the comparison test behind normal convergence.

For continuous functions on a proper metric space, a summable bound on their norms on a ball
from some index onward extends to a summable bound at every index
(`TauCeti.exists_summable_bound_of_norm_add_le`).

If `r (x, y) = O(‖y - x‖ ^ 2)` uniformly on a set `K`, then `r` is absolutely summable along every
family of pairs of points of `K` whose differences are square-summable
(`TauCeti.summable_norm_of_forall_norm_le_mul_sq`).

A family whose finite partial sums are not Cauchy, for instance a non-summable family in a complete
space, has pairwise disjoint finite blocks whose sums all have norm at least some fixed `ε > 0`
(`TauCeti.exists_pairwise_disjoint_le_norm_sum_of_not_cauchySeq`). Each block is chosen disjoint
from the union of the previous ones, through Mathlib's `exists_seq_of_forall_finset_exists'`.

When each finite subsum of an interval is bounded in norm by a fixed multiple of the interval
sum, ordered convergence to a specified limit is equivalent to unconditional convergence
(`TauCeti.hasSum_iff_tendsto_nat_of_norm_sum_Ico_le`), even in an incomplete group.

If every finite subsum of a family `g` in a complete group is bounded in norm by a fixed multiple
of the corresponding subsum of a summable family `f`, then `g` is summable
(`Summable.of_norm_sum_le`) and the same bound holds for the sums
(`Summable.norm_tsum_le_of_norm_sum_le`). This transfers unconditional convergence through
estimates proved only for finite sums.

## Provenance

`TauCeti.eNorm_le_add_tsum_eNorm_sub` is adapted from
`BrownianMotion/SemimartingaleIntegral/Closedness.lean` in
<https://github.com/RemyDegenne/brownian-motion> at commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Copyright (c) 2026 Rémy Degenne, Apache 2.0).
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

/-- If at most `N` terms of a family are nonzero, the squared norm of its sum is at most `N` times
the sum of the squared norms of the terms. -/
theorem HasSum.eNorm_sq_le_of_encard_le {ι E : Type*} [NormedAddCommGroup E] {f : ι → E} {s : E}
    (h : HasSum f s) {S : Set ι} (hf : ∀ i ∉ S, f i = 0) {N : ℕ} (hS : S.encard ≤ N) :
    ‖s‖ₑ ^ 2 ≤ N * ∑' i, ‖f i‖ₑ ^ 2 := by
  have hfin : S.Finite := Set.finite_of_encard_le_coe hS
  have hN : hfin.toFinset.card ≤ N := by
    rw [hfin.encard_eq_coe_toFinset_card] at hS
    exact_mod_cast hS
  have hs : s = ∑ i ∈ hfin.toFinset, f i :=
    h.unique (hasSum_sum_of_ne_finset_zero fun i hi ↦ hf i fun hiS ↦ hi (hfin.mem_toFinset.2 hiS))
  have hreal : ‖s‖ ^ 2 ≤ N * ∑ i ∈ hfin.toFinset, ‖f i‖ ^ 2 := by
    calc ‖s‖ ^ 2 ≤ (∑ i ∈ hfin.toFinset, ‖f i‖) ^ 2 := by
          rw [hs]
          gcongr
          exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq.trans (by gcongr)
  have hsq (x : E) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
  calc ‖s‖ₑ ^ 2 ≤ ENNReal.ofReal (N * ∑ i ∈ hfin.toFinset, ‖f i‖ ^ 2) :=
        (hsq s).trans_le (ENNReal.ofReal_le_ofReal hreal)
    _ = N * ∑ i ∈ hfin.toFinset, ‖f i‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        simp only [hsq]
    _ ≤ N * ∑' i, ‖f i‖ₑ ^ 2 := by
        gcongr
        exact sum_le_tsum _

/-- If every finite subsum of `g` is bounded in norm by a fixed multiple of the corresponding
subsum of a summable family `f`, and the target of `g` is complete, then `g` is summable. -/
theorem Summable.of_norm_sum_le {ι E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [CompleteSpace F] {f : ι → E} {g : ι → F} {C : ℝ}
    (hf : Summable f) (h : ∀ s : Finset ι, ‖∑ i ∈ s, g i‖ ≤ C * ‖∑ i ∈ s, f i‖) :
    Summable g := by
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := hf.vanishing (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (|C| + 1)))
  refine ⟨s, fun t ht ↦ ?_⟩
  calc
    ‖∑ i ∈ t, g i‖ ≤ C * ‖∑ i ∈ t, f i‖ := h t
    _ ≤ |C| * ‖∑ i ∈ t, f i‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    _ ≤ |C| * (ε / (|C| + 1)) :=
      mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 (hs t ht)).le (abs_nonneg C)
    _ < ε := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg C]

/-- If every finite subsum of a summable family `g` is bounded in norm by a fixed multiple of the
corresponding subsum of a summable family `f`, the same bound holds for their sums. -/
theorem Summable.norm_tsum_le_of_norm_sum_le {ι E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : ι → E} {g : ι → F} {C : ℝ} (hf : Summable f)
    (hg : Summable g) (h : ∀ s : Finset ι, ‖∑ i ∈ s, g i‖ ≤ C * ‖∑ i ∈ s, f i‖) :
    ‖∑' i, g i‖ ≤ C * ‖∑' i, f i‖ :=
  le_of_tendsto_of_tendsto' hg.hasSum.norm (hf.hasSum.norm.const_mul C) h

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

/-- If `∑ ‖a‖² w` and `∑ ‖b‖² w` converge, then so does `∑ ‖a - b‖² w`. -/
theorem _root_.Summable.norm_sub_sq_mul {ι E : Type*}
    [SeminormedAddCommGroup E] {w : ι → ℝ} {a b : ι → E}
    (ha : Summable fun j ↦ ‖a j‖ ^ 2 * w j) (hb : Summable fun j ↦ ‖b j‖ ^ 2 * w j) :
    Summable fun j ↦ ‖a j - b j‖ ^ 2 * w j := by
  refine Summable.of_norm_bounded ((ha.abs.add hb.abs).mul_left 2) fun j ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  have h1 : ‖a j - b j‖ ^ 2 ≤ 2 * (‖a j‖ ^ 2 + ‖b j‖ ^ 2) := by
    simpa using norm_sub_sq_le_two_mul (a j) (b j) 0
  exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg (w j))).trans_eq (by ring)

/-- Every term of a sequence is bounded in norm by the norm of the first term plus the sum of the
norms of the increments. -/
theorem eNorm_le_add_tsum_eNorm_sub {E : Type*} [SeminormedAddGroup E] (u : ℕ → E) (n : ℕ) :
    ‖u n‖ₑ ≤ ‖u 0‖ₑ + ∑' j, ‖u (j + 1) - u j‖ₑ := by
  -- Without commutativity, `‖a - b‖ₑ` is the distance from `-a` to `-b`, not from `a` to `b`.
  have hsum := edist_le_range_sum_edist (fun j ↦ -u j) n
  simp only [eDist_eq_eNorm_neg_add, neg_neg, ← sub_eq_add_neg, eNorm_sub_rev (u _) (u (_ + 1)),
    eNorm_sub_rev (u 0)] at hsum
  calc ‖u n‖ₑ = ‖u n - u 0 + u 0‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖u n - u 0‖ₑ + ‖u 0‖ₑ := eNorm_add_le _ _
    _ ≤ ‖u 0‖ₑ + ∑' j, ‖u (j + 1) - u j‖ₑ := by
      rw [add_comm]
      gcongr
      exact hsum.trans (sum_le_tsum _)

/-- A series of suprema over `K` of norms is summable as soon as each norm is bounded on `K` by the
corresponding term of a summable real series. -/
theorem summable_iSup_norm_of_le {ι α E : Type*} [SeminormedAddGroup E] {u : ι → α → E}
    {g : ι → ℝ} {K : Set α} (hg : Summable g) (hu : ∀ i, ∀ x ∈ K, ‖u i x‖ ≤ g i) :
    Summable fun i ↦ ⨆ x : K, ‖u i x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  exact hg.of_nonneg_of_le (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    fun i ↦ Real.iSup_le (fun x ↦ hu i x x.property) ((norm_nonneg _).trans (hu i w hw))

/-- A sequence of continuous functions on a proper metric space that is bounded on a ball about `p`
from the index `M` on by a summable sequence, `‖T (M + k) q‖ ≤ u k`, is bounded on that ball at
every index by a summable sequence: the first `M` functions are bounded on the compact closed
ball. -/
theorem exists_summable_bound_of_norm_add_le {X F : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [SeminormedAddCommGroup F] {T : ℕ → X → F} (hT : ∀ n, Continuous (T n)) {p : X} {ε : ℝ}
    {M : ℕ} {u : ℕ → ℝ} (hu : Summable u)
    (hbound : ∀ k, ∀ q ∈ Metric.ball p ε, ‖T (M + k) q‖ ≤ u k) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n, ∀ q ∈ Metric.ball p ε, ‖T n q‖ ≤ v n := by
  choose B hB using fun n ↦ (isCompact_closedBall p ε).exists_bound_of_continuousOn
    (hT n).continuousOn
  refine ⟨fun n ↦ if n < M then B n else u (n - M), ?_, fun n q hq ↦ ?_⟩
  · rw [← summable_nat_add_iff M]
    exact hu.congr fun k ↦ by simp
  · dsimp only
    split_ifs with hn
    · exact hB n q (Metric.ball_subset_closedBall hq)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      rw [Nat.add_sub_cancel_left]
      exact hbound k q hq

/-- Let `r (x, y) = O(‖y - x‖ ^ 2)` as `‖y - x‖ → 0`, uniformly on a set `K`. Then `r` is absolutely
summable along every family of pairs of points of `K` whose differences are square-summable. -/
theorem summable_norm_of_forall_norm_le_mul_sq {ι E G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup G] {r : E × E → G} {K : Set E}
    (hr : ∃ δ > 0, ∃ c, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ → ‖r (x, y)‖ ≤ c * ‖y - x‖ ^ 2)
    {x y : ι → E} (hx : ∀ i, x i ∈ K) (hy : ∀ i, y i ∈ K)
    (hxy : Summable fun i ↦ ‖y i - x i‖ ^ 2) :
    Summable fun i ↦ ‖r (x i, y i)‖ := by
  obtain ⟨δ, hδ, c, h⟩ := hr
  refine .of_norm_bounded_eventually (hxy.mul_left c) ?_
  filter_upwards [hxy.tendsto_cofinite_zero.eventually_lt_const (sq_pos_of_pos hδ)] with i hi
  simpa using h _ (hx i) _ (hy i) (lt_of_pow_lt_pow_left₀ 2 hδ.le hi)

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
