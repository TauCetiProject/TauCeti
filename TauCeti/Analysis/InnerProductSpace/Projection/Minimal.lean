/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex projections: nonexpansiveness, nested projections and tail convex combinations

Let `K : ℕ → Set E` be a decreasing sequence of convex subsets of a real inner product space `E`,
and let `p n ∈ K n` minimize the distance `‖u - w‖` to a fixed point `u : E` over `w ∈ K n`. When
the distances `‖u - p n‖` are bounded above, the parallelogram identity gives
`‖p m - p n‖ ^ 2 ≤ 2 * (‖u - p n‖ ^ 2 - ‖u - p m‖ ^ 2)` for `m ≤ n`, so `p` is a Cauchy sequence.

In particular, in a complete real inner product space a decreasing sequence of nonempty closed
convex sets, the first of which is bounded, has a common point: the points of least norm converge
to it. This needs no weak topology. As a consequence, if a continuous linear map `J` out of such a
space sends points of norm at most `R + ε` to within `ε` of `g`, for every `ε > 0`, then `g = J w`
for some `w` of norm at most `R`: the sets of approximate preimages are nested, closed, convex and
bounded. This realizes limits of approximations with controlled norms, for instance in a Sobolev
space defined as a completion.

Convexity is not needed to select a Cauchy sequence from a decreasing sequence of sets: it is enough
that any two points `x, y` of `K n` have a "midpoint" `z ∈ K n` with `‖z‖ ^ 2 ≤ ⟪x, y⟫`, and that
every `K n` meets a fixed ball.

Applying the nested-intersection result to the closed tail convex hulls
`closure (convexHull ℝ (f '' Set.Ici n))`
of a bounded sequence `f : ℕ → E` in a complete real inner product space yields a Hilbert-space form
of Mazur's lemma without passing through the weak topology: there exists a sequence `w : ℕ → E` of
finite tail convex combinations `w n ∈ convexHull ℝ (f '' Set.Ici n)` that converges in norm.

A point `p ∈ K` of a convex set is a nearest point of `K` to `x` exactly when it satisfies the
variational inequality `⟪x - p, w - p⟫ ≤ 0` for every `w ∈ K` (Mathlib's
`norm_eq_iInf_iff_real_inner_le_zero`). Two solutions of such variational inequalities are no
farther apart than the points they solve for, so the nearest point is unique and the metric
projection onto a nonempty complete convex set is `1`-Lipschitz
(`IsComplete.lipschitzWith_one_metricProj` in
`TauCeti.Analysis.InnerProductSpace.Projection.MetricProj`).

## Main results

* `TauCeti.norm_sub_sq_le_inner_of_inner_sub_le_zero`,
  `TauCeti.norm_sub_le_norm_sub_of_inner_sub_le_zero`: solutions of variational inequalities are
  firmly nonexpansive, hence nonexpansive.
* `TauCeti.norm_sub_sq_add_norm_sub_sq_le_of_inner_sub_le_zero`: a solution `p` of the
  variational inequality at `x` satisfies `‖p - u‖ ^ 2 + ‖x - p‖ ^ 2 ≤ ‖x - u‖ ^ 2`.
* `Convex.isMinOn_norm_sub_iff_real_inner_le_zero`: for convex `K` and `v ∈ K`, `v` is a nearest
  point of `K` to `x` if and only if it satisfies the variational inequality.
* `TauCeti.cauchySeq_of_antitone_convex_norm_sub_le`: metric projections onto a decreasing sequence
  of convex sets with bounded distances form a Cauchy sequence.
* `Antitone.exists_forall_mem_cauchySeq_of_norm_sq_le_inner`: a decreasing sequence of sets which
  meet a fixed ball and have midpoints with `‖z‖ ^ 2 ≤ ⟪x, y⟫` has a Cauchy selection.
* `TauCeti.exists_tendsto_of_antitone_isClosed_convex_norm_sub_le`: in a complete real inner product
  space, those metric projections converge in norm to a point of `⋂ n, K n`.
* `TauCeti.nonempty_iInter_of_antitone_isClosed_convex`: nested nonempty closed convex sets, the
  first of which is bounded, have a common point.
* `ContinuousLinearMap.exists_norm_le_apply_eq_of_forall`: approximate preimages with norms at most
  `R + ε` for every `ε > 0` give an exact preimage of norm at most `R`.
* `TauCeti.exists_tendsto_mem_convexHull_image_Ici`: every bounded sequence in a complete real inner
  product space admits a norm-convergent sequence of finite tail convex combinations.
* `TauCeti.exists_tendsto_sum_smul_of_isBounded_range`: explicit-coefficient form giving finite sets
  `s n : Finset ℕ` and nonnegative weights `w n` summing to `1` such that
  `∑ i ∈ s n, w n i • f (n + i)` converges in norm.
* `TauCeti.exists_mem_forall_norm_le_of_isComplete_convex`: over any `RCLike` field, a nonempty
  complete convex set has an element of least norm.
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Solutions of variational inequalities are firmly nonexpansive.** If `p` and `p'` satisfy
the variational inequalities `⟪x - p, p' - p⟫ ≤ 0` and `⟪x' - p', p - p'⟫ ≤ 0`, as nearest points
`p` of a convex set to `x` and `p'` to `x'` do, then `‖p - p'‖ ^ 2 ≤ ⟪x - x', p - p'⟫`. -/
theorem norm_sub_sq_le_inner_of_inner_sub_le_zero {x x' p p' : E} (h : ⟪x - p, p' - p⟫ ≤ 0)
    (h' : ⟪x' - p', p - p'⟫ ≤ 0) : ‖p - p'‖ ^ 2 ≤ ⟪x - x', p - p'⟫ := by
  have hxx : x - x' = (x - p) - (x' - p') + (p - p') := by abel
  rw [← neg_sub p p', inner_neg_right] at h
  rw [hxx, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- **Solutions of variational inequalities are nonexpansive.** If `p` and `p'` satisfy the
variational inequalities `⟪x - p, p' - p⟫ ≤ 0` and `⟪x' - p', p - p'⟫ ≤ 0`, as nearest points
`p` of a convex set to `x` and `p'` to `x'` do, then `‖p - p'‖ ≤ ‖x - x'‖`. -/
theorem norm_sub_le_norm_sub_of_inner_sub_le_zero {x x' p p' : E} (h : ⟪x - p, p' - p⟫ ≤ 0)
    (h' : ⟪x' - p', p - p'⟫ ≤ 0) : ‖p - p'‖ ≤ ‖x - x'‖ := by
  nlinarith [norm_sub_sq_le_inner_of_inner_sub_le_zero h h',
    real_inner_le_norm (x - x') (p - p'), norm_nonneg (p - p'), norm_nonneg (x - x')]

/-- **The projection inequality of a variational inequality.** If `⟪x - p, u - p⟫ ≤ 0`, as for a
nearest point `p` of a convex set to `x` and a point `u` of the set, then
`‖p - u‖ ^ 2 + ‖x - p‖ ^ 2 ≤ ‖x - u‖ ^ 2`. No set is involved. -/
theorem norm_sub_sq_add_norm_sub_sq_le_of_inner_sub_le_zero {x p u : E}
    (h : ⟪x - p, u - p⟫ ≤ 0) : ‖p - u‖ ^ 2 + ‖x - p‖ ^ 2 ≤ ‖x - u‖ ^ 2 := by
  have hneg : ⟪x - p, p - u⟫ = -⟪x - p, u - p⟫ := by rw [← inner_neg_right, neg_sub]
  have hsplit : x - u = (x - p) + (p - u) := by abel
  rw [hsplit, norm_add_sq_real, hneg]
  linarith

/-- **Nearest points of a convex set by the variational inequality.** For a convex set `K` in a
real inner product space and `v ∈ K`, `v` is a nearest point of `K` to `x` if and only if
`⟪x - v, w - v⟫ ≤ 0` for every `w ∈ K`. Neither completeness nor closedness is needed. -/
theorem _root_.Convex.isMinOn_norm_sub_iff_real_inner_le_zero {K : Set E} (hK : Convex ℝ K)
    {x v : E} (hv : v ∈ K) :
    IsMinOn (fun c ↦ ‖x - c‖) K v ↔ ∀ w ∈ K, ⟪x - v, w - v⟫ ≤ 0 := by
  have : Nonempty K := ⟨⟨v, hv⟩⟩
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖x - w‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  rw [← norm_eq_iInf_iff_real_inner_le_zero hK hv, isMinOn_iff]
  exact ⟨fun h ↦ le_antisymm (le_ciInf fun w ↦ h w w.property) (ciInf_le hbdd ⟨v, hv⟩),
    fun h w hw ↦ h ▸ ciInf_le hbdd ⟨w, hw⟩⟩

/-- Let `K : ℕ → Set E` be a decreasing sequence of convex sets in a real inner product space, and
suppose `p n ∈ K n` minimizes `‖u - w‖` over `w ∈ K n`. If the minimal distances `‖u - p n‖` are
bounded above, then `p` is a Cauchy sequence. -/
theorem cauchySeq_of_antitone_convex_norm_sub_le {K : ℕ → Set E} (hanti : Antitone K)
    (hconv : ∀ n, Convex ℝ (K n)) {u : E} {p : ℕ → E} (hp_mem : ∀ n, p n ∈ K n)
    (hp_min : ∀ n, ∀ w ∈ K n, ‖u - p n‖ ≤ ‖u - w‖)
    (hbdd : BddAbove (range fun n ↦ ‖u - p n‖)) :
    CauchySeq p := by
  let d : ℕ → ℝ := fun n ↦ ‖u - p n‖ ^ 2
  have hd_mono : Monotone d := fun m n hmn ↦
    pow_le_pow_left₀ (norm_nonneg _) (hp_min m (p n) (hanti hmn (hp_mem n))) 2
  have hd_bdd : BddAbove (range d) := by
    obtain ⟨C, hC⟩ := hbdd
    exact ⟨C ^ 2, forall_mem_range.2 fun n ↦
      pow_le_pow_left₀ (norm_nonneg _) (hC ⟨n, rfl⟩) 2⟩
  have hd_cauchy : CauchySeq d := (tendsto_atTop_ciSup hd_mono hd_bdd).cauchySeq
  have hpar {m n : ℕ} (hmn : m ≤ n) : ‖p m - p n‖ ^ 2 ≤ 2 * (d n - d m) := by
    have hmid_mem : (2 : ℝ)⁻¹ • (p m + p n) ∈ K m := by
      rw [smul_add]
      exact hconv m (hp_mem m) (hanti hmn (hp_mem n)) (by positivity) (by positivity) (by ring)
    have hmid_le : ‖u - p m‖ ≤ ‖u - (2 : ℝ)⁻¹ • (p m + p n)‖ := hp_min m _ hmid_mem
    have htwo_mid : (2 : ℝ) • (u - (2 : ℝ)⁻¹ • (p m + p n)) = (u - p n) + (u - p m) := by
      have htwo : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by ring
      rw [smul_sub, smul_smul, htwo, one_smul, two_smul ℝ u]
      abel
    have hsum_norm : 2 * ‖u - p m‖ ≤ ‖(u - p n) + (u - p m)‖ := by
      calc
        2 * ‖u - p m‖ ≤ 2 * ‖u - (2 : ℝ)⁻¹ • (p m + p n)‖ := by gcongr
        _ = ‖(2 : ℝ) • (u - (2 : ℝ)⁻¹ • (p m + p n))‖ := by
          rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        _ = ‖(u - p n) + (u - p m)‖ := by rw [htwo_mid]
    have hsum_sq : 4 * d m ≤ ‖(u - p n) + (u - p m)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hsum_norm 2
      linarith
    have hdiff : (u - p n) - (u - p m) = p m - p n := by abel
    have hplaw := parallelogram_law_with_norm ℝ (u - p n) (u - p m)
    rw [hdiff] at hplaw
    linarith
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hd_cauchy (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hsq_lt : dist (p m) (p n) ^ 2 < ε ^ 2 := by
    rcases le_total m n with hmn | hnm
    · rw [dist_eq_norm]
      have hdm : d n - d m ≤ dist (d m) (d n) := by
        rw [Real.dist_eq, abs_sub_comm]
        exact le_abs_self _
      linarith [hpar hmn, hN m hm n hn]
    · rw [dist_comm, dist_eq_norm]
      have hdn : d m - d n ≤ dist (d n) (d m) := by
        rw [Real.dist_eq, abs_sub_comm]
        exact le_abs_self _
      linarith [hpar hnm, hN n hn m hm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- **Cauchy selection from a decreasing sequence of sets.** Let `D n` be a decreasing sequence of
sets in a real inner product space which all meet the ball of radius `C`, such that any `x, y ∈ D n`
have a "midpoint" `z ∈ D n` with `‖z‖ ^ 2 ≤ ⟪x, y⟫`. Then there are points `x n ∈ D n`, of almost
minimal norm, that form a Cauchy sequence. -/
theorem _root_.Antitone.exists_forall_mem_cauchySeq_of_norm_sq_le_inner {D : ℕ → Set E}
    (hD : Antitone D) {C : ℝ} (hbdd : ∀ n, ∃ x ∈ D n, ‖x‖ ≤ C)
    (hmid : ∀ n, ∀ x ∈ D n, ∀ y ∈ D n, ∃ z ∈ D n, ‖z‖ ^ 2 ≤ ⟪x, y⟫) :
    ∃ x : ℕ → E, (∀ n, x n ∈ D n) ∧ CauchySeq x := by
  have hne (n : ℕ) : (D n).Nonempty := (hbdd n).imp fun _ h ↦ h.1
  let I (n : ℕ) : ℝ := sInf ((fun x ↦ ‖x‖ ^ 2) '' D n)
  have hbelow (n : ℕ) : BddBelow ((fun x ↦ ‖x‖ ^ 2) '' D n) :=
    ⟨0, forall_mem_image.2 fun x _ ↦ sq_nonneg ‖x‖⟩
  have hI_le {n : ℕ} {x : E} (hx : x ∈ D n) : I n ≤ ‖x‖ ^ 2 :=
    csInf_le (hbelow n) (mem_image_of_mem _ hx)
  have hI_mono : Monotone I := fun m n hmn ↦
    csInf_le_csInf (hbelow m) ((hne n).image _) (image_mono (hD hmn))
  have hI_bdd : BddAbove (range I) := by
    refine ⟨C ^ 2, forall_mem_range.2 fun n ↦ ?_⟩
    obtain ⟨x, hx, hxC⟩ := hbdd n
    exact (hI_le hx).trans (pow_le_pow_left₀ (norm_nonneg x) hxC 2)
  have hI_lim : Tendsto I atTop (𝓝 (⨆ n, I n)) := tendsto_atTop_ciSup hI_mono hI_bdd
  have hx (n : ℕ) : ∃ x ∈ D n, ‖x‖ ^ 2 < I n + 1 / ((n : ℝ) + 1) := by
    simpa using exists_lt_of_csInf_lt ((hne n).image _)
      (lt_add_of_pos_right (I n) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))
  choose x hxD hxI using hx
  refine ⟨x, hxD, Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_⟩
  -- the bound on `‖x n - x N‖ ^ 2` for `N ≤ n` tends to `0` as `N → ∞`
  have hlim : Tendsto (fun N : ℕ ↦ (⨆ n, I n) - I N + 2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, add_zero] using (hI_lim.const_sub (⨆ n, I n)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨z, hz, hz_le⟩ := hmid N _ (hD hn (hxD n)) _ (hxD N)
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hn
  have h2 : I n ≤ ⨆ n, I n := le_ciSup hI_bdd n
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [norm_sub_sq_real]
  linarith [hxI n, hxI N, hI_le hz]

section Complete

variable [CompleteSpace E]

/-- In a complete real inner product space, metric projections onto a decreasing sequence of closed
convex sets with bounded distances converge in norm to a point of the intersection `⋂ n, K n`. -/
theorem exists_tendsto_of_antitone_isClosed_convex_norm_sub_le {K : ℕ → Set E}
    (hanti : Antitone K) (hclosed : ∀ n, IsClosed (K n)) (hconv : ∀ n, Convex ℝ (K n)) {u : E}
    {p : ℕ → E} (hp_mem : ∀ n, p n ∈ K n)
    (hp_min : ∀ n, ∀ w ∈ K n, ‖u - p n‖ ≤ ‖u - w‖)
    (hbdd : BddAbove (range fun n ↦ ‖u - p n‖)) :
    ∃ v ∈ ⋂ n, K n, Tendsto p atTop (𝓝 v) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_antitone_convex_norm_sub_le hanti hconv hp_mem hp_min hbdd)
  refine ⟨v, mem_iInter.2 fun n ↦ ?_, hv⟩
  exact (hclosed n).mem_of_tendsto hv
    ((eventually_ge_atTop n).mono fun m hm ↦ hanti hm (hp_mem m))

/-- **Nested closed convex sets in a Hilbert space meet.** In a complete real inner product space,
a decreasing sequence of nonempty closed convex sets, the first of which is bounded, has nonempty
intersection. -/
theorem nonempty_iInter_of_antitone_isClosed_convex {K : ℕ → Set E} (hanti : Antitone K)
    (hne : ∀ n, (K n).Nonempty) (hclosed : ∀ n, IsClosed (K n)) (hconv : ∀ n, Convex ℝ (K n))
    (hbdd : Bornology.IsBounded (K 0)) : (⋂ n, K n).Nonempty := by
  choose p hp_mem hp_eq using fun n ↦
    exists_norm_eq_iInf_of_complete_convex (hne n) (hclosed n).isComplete (hconv n) 0
  have hp_min (n : ℕ) (w : E) (hw : w ∈ K n) : ‖(0 : E) - p n‖ ≤ ‖(0 : E) - w‖ := by
    rw [hp_eq n]
    exact ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨w, hw⟩ : K n)
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hbdd
  obtain ⟨v, hv, -⟩ := exists_tendsto_of_antitone_isClosed_convex_norm_sub_le hanti hclosed hconv
    hp_mem hp_min ⟨C, forall_mem_range.2 fun n ↦ by
      simpa using hC (hanti (Nat.zero_le n) (hp_mem n))⟩
  exact ⟨v, hv⟩

open Metric in
/-- **Exact preimages from approximate ones.** Let `J : E →L[ℝ] F` be a continuous linear map out
of a complete real inner product space. If for every `ε > 0` some point of norm at most `R + ε` is
sent within `ε` of `g`, then `g = J w` for some `w` of norm at most `R`. -/
theorem _root_.ContinuousLinearMap.exists_norm_le_apply_eq_of_forall {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (J : E →L[ℝ] F) {g : F} {R : ℝ}
    (h : ∀ ε > 0, ∃ v, ‖v‖ ≤ R + ε ∧ ‖J v - g‖ ≤ ε) : ∃ w, ‖w‖ ≤ R ∧ J w = g := by
  set K : ℕ → Set E := fun n ↦ closedBall 0 (R + 1 / (n + 1)) ∩ J ⁻¹' closedBall g (1 / (n + 1))
  have hK : Antitone K := by
    intro n k hnk
    have h1 : (1 : ℝ) / (k + 1) ≤ 1 / (n + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
    exact inter_subset_inter (closedBall_subset_closedBall (by linarith))
      (preimage_mono (closedBall_subset_closedBall h1))
  obtain ⟨w, hw⟩ := nonempty_iInter_of_antitone_isClosed_convex hK
    (fun n ↦ by
      obtain ⟨v, hv, hJv⟩ := h (1 / (n + 1)) (by positivity)
      exact ⟨v, by rwa [mem_closedBall, dist_zero_right], by
        rwa [mem_preimage, mem_closedBall, dist_eq_norm]⟩)
    (fun n ↦ isClosed_closedBall.inter (isClosed_closedBall.preimage J.continuous))
    (fun n ↦ (convex_closedBall _ _).inter ((convex_closedBall _ _).linear_preimage J.toLinearMap))
    (isBounded_closedBall.subset inter_subset_left)
  have hw' (n : ℕ) := mem_iInter.1 hw n
  refine ⟨w, le_of_forall_pos_lt_add fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h1 := (hw' n).1
    rw [mem_closedBall, dist_zero_right] at h1
    linarith
  · rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h2 := (hw' n).2
    rw [mem_preimage, mem_closedBall, dist_eq_norm] at h2
    linarith

/-- **Norm-convergent tail convex combinations in a Hilbert space.** Every bounded sequence
`f : ℕ → E` in a complete real inner product space admits a vector `v : E` and a sequence
`w : ℕ → E` of finite convex combinations `w n ∈ convexHull ℝ (f '' Set.Ici n)` such that `w`
converges to `v` in norm. -/
theorem exists_tendsto_mem_convexHull_image_Ici {f : ℕ → E}
    (hbdd : Bornology.IsBounded (range f)) :
    ∃ (v : E) (w : ℕ → E), (∀ n, w n ∈ convexHull ℝ (f '' Ici n)) ∧
      Tendsto w atTop (𝓝 v) := by
  let K : ℕ → Set E := fun n ↦ closure (convexHull ℝ (f '' Ici n))
  have hK_anti : Antitone K := fun m n hmn ↦
    closure_mono (convexHull_mono (image_mono (Ici_subset_Ici.2 hmn)))
  have hK_ne (n : ℕ) : (K n).Nonempty :=
    ⟨f n, subset_closure (subset_convexHull ℝ _ ⟨n, self_mem_Ici, rfl⟩)⟩
  have hK_closed (n : ℕ) : IsClosed (K n) := isClosed_closure
  have hK_conv (n : ℕ) : Convex ℝ (K n) := (convex_convexHull ℝ _).closure
  obtain ⟨v, hv⟩ := nonempty_iInter_of_antitone_isClosed_convex hK_anti hK_ne hK_closed hK_conv
    ((isBounded_convexHull.2 (hbdd.subset (image_subset_range _ _))).closure)
  have hw_ex (n : ℕ) :
      ∃ w ∈ convexHull ℝ (f '' Ici n), dist v w < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.1 (mem_iInter.1 hv n) _ (by positivity)
  choose w hw_mem hw_dist using hw_ex
  refine ⟨v, w, hw_mem, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_comm (w n) v).trans_le (hw_dist n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Explicit norm-convergent tail convex combinations in a Hilbert space.** Every bounded
sequence `f : ℕ → E` in a complete real inner product space admits a vector `v : E`, finite index
sets `s : ℕ → Finset ℕ`, and weights `w : ℕ → ℕ → ℝ` with `∀ i ∈ s n, 0 ≤ w n i` and
`∑ i ∈ s n, w n i = 1` such that `∑ i ∈ s n, w n i • f (n + i)` converges to `v` in norm. -/
theorem exists_tendsto_sum_smul_of_isBounded_range {f : ℕ → E}
    (hbdd : Bornology.IsBounded (range f)) :
    ∃ (v : E) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      (∀ n i, i ∈ s n → 0 ≤ w n i) ∧ (∀ n, ∑ i ∈ s n, w n i = 1) ∧
      Tendsto (fun n ↦ ∑ i ∈ s n, w n i • f (n + i)) atTop (𝓝 v) := by
  obtain ⟨v, y, hy_mem, hy_tendsto⟩ := exists_tendsto_mem_convexHull_image_Ici hbdd
  have himg (n : ℕ) : f '' Ici n = range fun i ↦ f (n + i) := by
    simpa only [Nat.add_comm] using (Set.range_add_eq_image_Ici (f := f) (k := n)).symm
  have hunpack (n : ℕ) :
      ∃ (s : Finset ℕ) (w : ℕ → ℝ),
        (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧ ∑ i ∈ s, w i • f (n + i) = y n := by
    have hyn := hy_mem n
    rw [himg n, convexHull_range_eq_exists_affineCombination] at hyn
    obtain ⟨s, w, hw, hsum, hcomb⟩ := hyn
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hcomb
    exact ⟨s, w, hw, hsum, hcomb⟩
  choose s w hw0 hw1 hsum_eq using hunpack
  exact ⟨v, s, w, hw0, hw1, hy_tendsto.congr fun n ↦ (hsum_eq n).symm⟩

end Complete

end InnerProduct

section RCLike

open scoped InnerProductSpace

/-- **Minimal-norm element of a complete convex set.** In an inner product space over an `RCLike`
field `𝕜`, a nonempty complete set which is convex for a real scalar action compatible with that
of `𝕜` has an element of least norm. The field `𝕜` is explicit, since only the instances on `E`
mention it. -/
theorem exists_mem_forall_norm_le_of_isComplete_convex (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    {C : Set E} (hne : C.Nonempty)
    (hc : IsComplete C) (hconv : Convex ℝ C) : ∃ η ∈ C, ∀ w ∈ C, ‖η‖ ≤ ‖w‖ := by
  -- The real inner product `re ⟪x, y⟫` is built on the given `NormedSpace ℝ E`, rather than taken
  -- from `InnerProductSpace.rclikeToReal`, whose real scalar action is the restriction of the
  -- `𝕜`-action and is not syntactically the given one in which `C` is convex.
  let : InnerProductSpace ℝ E :=
    { ‹NormedSpace ℝ E› with
      inner x y := RCLike.re ⟪x, y⟫_𝕜
      norm_sq_eq_re_inner := norm_sq_eq_re_inner
      conj_inner_symm x y := inner_re_symm (𝕜 := 𝕜) y x
      add_left x y z := by rw [inner_add_left, map_add]
      smul_left x y r := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul, conj_trivial] }
  obtain ⟨η, hηC, hη⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hconv 0
  refine ⟨η, hηC, fun w hw ↦ ?_⟩
  have := ciInf_le (f := fun w : C ↦ ‖(0 : E) - w‖)
    ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ ⟨w, hw⟩
  rwa [← hη, zero_sub, norm_neg, zero_sub, norm_neg] at this

end RCLike

end TauCeti
