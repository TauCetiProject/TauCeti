/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.Jumps
import TauCeti.Topology.Instances.NNReal
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.Cadlag.Modulus

/-!
# Covariation sums of càdlàg paths

Let `f, g : ℝ≥0 → ℝ` be càdlàg, with `f` of bounded variation on `[s, t]`. Along grids from `s` to
`t` whose mesh tends to zero, the sums `∑ᵢ (f(tᵢ₊₁) - f(tᵢ)) (g(tᵢ₊₁) - g(tᵢ))` of products of
increments converge to `∑_{u ∈ (s, t]} Δf(u) Δg(u)`, the sum of the products of the jumps
`Δf(u) = f u - f(u-)` and `Δg(u) = g u - g(u-)`. The products of the jumps are absolutely summable,
since the jumps of `f` are. In particular the limit is `0` when `f` and `g` have no common jump in
`(s, t]`; for continuous paths compare
`UniformContinuousOn.tendsto_sum_sub_mul_sub_of_boundedVariationOn`.

This pathwise identity shows that a finite-variation càdlàg path and a càdlàg path without common
jumps have vanishing discrete covariation, as in the proof that the jumps of a Lévy process in a
set bounded away from `0` split off independently of the rest of the process.

* `BoundedVariationOn.summable_abs_sub_leftLim_mul_sub_leftLim`: the products of the jumps are
  absolutely summable.
* `BoundedVariationOn.tendsto_sum_sub_mul_sub_of_isCadlag`: convergence along any family of monotone
  grids from `s` to `t` whose mesh tends to zero.
* `BoundedVariationOn.tendsto_sum_mul_grid`: convergence along the uniform grids
  `s + k (t - s) / (n + 1)`, `k ≤ n + 1`.
* `TauCeti.sum_mul_self_grid_eq`: if every increment of `f` over a uniform grid is `0` or `1`, the
  squared increments add up to `f t - f s`.

## Implementation notes

Fix `ε > 0`. Only finitely many jumps of `g` in `(s, t]` exceed `ε`. On a fine grid, each of them
lies in its own cell, where the product of the increments is close to the product of the jumps,
by right-continuity and the existence of left limits. On every other cell the increment of `g` is
at most `3 ε` (`IsCadlag.exists_pos_forall_dist_lt`), so those cells contribute at most `3 ε` times
the variation of `f`, and the jumps of `g` of size at most `ε` contribute at most `ε` times the
variation of `f` to the limit (`BoundedVariationOn.tsum_dist_leftLim_le`).

## References

* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités,
  Lecture Notes in Mathematics 307, Springer, 1973, Chapitre I, translated by P. Ouwehand as
  *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, Theorem 2.1.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace BoundedVariationOn

variable {f g : ℝ≥0 → ℝ} {s t : ℝ≥0}

/-- If `f` has bounded variation on `[s, t]` and `g` is càdlàg, the products of the jumps of `f` and
`g` at the times of `(s, t]` are absolutely summable. -/
theorem summable_abs_sub_leftLim_mul_sub_leftLim (hfv : BoundedVariationOn f (Icc s t))
    (hg : IsCadlag g) :
    Summable fun x : Ioc s t ↦ |(f x - f.leftLim x) * (g x - g.leftLim x)| := by
  obtain ⟨C, hC⟩ := hg.exists_forall_dist_leftLim_le t
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_)
    (hfv.summable_dist_leftLim.mul_right C)
  rw [abs_mul, Real.dist_eq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_sub_comm, ← Real.dist_eq]
  exact hC x x.property.2

section Grid

variable {n : ℕ} {u : ℕ → ℝ≥0}

/-- The deterministic estimate behind `tendsto_sum_sub_mul_sub_of_isCadlag`, on one grid. If each
cell holds at most one point of `J`, the increment of `g` over every cell without a point of `J`
is at most `3 ε`, and over a cell holding `x ∈ J` the product of the increments is within `η` of
`a x`, then the covariation sum is within `3 ε V + η #J` of `∑_{x ∈ J} a x`. -/
private theorem abs_sum_sub_mul_sub_sub_sum_le (hfv : BoundedVariationOn f (Icc s t))
    (hu : MonotoneOn u (Iic n)) (hs : u 0 = s) (ht : u n = t) {J : Finset ℝ≥0}
    (hJ : ∀ x ∈ J, x ∈ Ioc s t) (a : ℝ≥0 → ℝ) {ε η : ℝ} (hε : 0 ≤ ε)
    (hone : ∀ i < n, ∀ x ∈ J, ∀ y ∈ J, x ∈ Ioc (u i) (u (i + 1)) →
      y ∈ Ioc (u i) (u (i + 1)) → x = y)
    (hfree : ∀ i < n, (∀ x ∈ J, x ∉ Ioc (u i) (u (i + 1))) →
      |g (u (i + 1)) - g (u i)| ≤ 3 * ε)
    (hnear : ∀ i < n, ∀ x ∈ J, x ∈ Ioc (u i) (u (i + 1)) →
      |(f (u (i + 1)) - f (u i)) * (g (u (i + 1)) - g (u i)) - a x| ≤ η) :
    |∑ i ∈ Finset.range n, (f (u (i + 1)) - f (u i)) * (g (u (i + 1)) - g (u i)) -
        ∑ x ∈ J, a x| ≤ 3 * ε * (eVariationOn f (Icc s t)).toReal + η * J.card := by
  classical
  have hJ' (x : ℝ≥0) (hx : x ∈ J) : x ∈ Ioc (u 0) (u n) := by
    rw [hs, ht]
    exact hJ x hx
  have hcard : (J.card : ℝ) =
      ∑ i ∈ Finset.range n, ((J.filter (· ∈ Ioc (u i) (u (i + 1)))).card : ℝ) := by
    simpa using hu.sum_eq_sum_range_sum_filter_mem_Ioc hJ' fun _ ↦ (1 : ℝ)
  have hvar : ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| ≤
      (eVariationOn f (Icc s t)).toReal := by
    have hmem (i : ℕ) (hi : i ≤ n) : u i ∈ Icc s t :=
      hs ▸ ht ▸ (hu.mono Icc_subset_Iic_self).mapsTo_Icc ⟨Nat.zero_le i, hi⟩
    simpa only [Real.dist_eq] using hfv.sum_dist_le hu hmem
  have hcell (i : ℕ) (hi : i ∈ Finset.range n) :
      |(f (u (i + 1)) - f (u i)) * (g (u (i + 1)) - g (u i)) -
          ∑ x ∈ J.filter (· ∈ Ioc (u i) (u (i + 1))), a x| ≤
        3 * ε * |f (u (i + 1)) - f (u i)| +
          η * ((J.filter (· ∈ Ioc (u i) (u (i + 1)))).card : ℝ) := by
    rw [Finset.mem_range] at hi
    rcases (J.filter (· ∈ Ioc (u i) (u (i + 1)))).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · -- A cell without a point of `J`.
      have hg := hfree i hi fun x hxJ hxc ↦ by
        have hx : x ∈ J.filter (· ∈ Ioc (u i) (u (i + 1))) := Finset.mem_filter.2 ⟨hxJ, hxc⟩
        rw [h] at hx
        exact Finset.notMem_empty x hx
      rw [h, Finset.sum_empty, sub_zero, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero,
        abs_mul]
      nlinarith [abs_nonneg (f (u (i + 1)) - f (u i))]
    · -- A cell holding exactly one point `x` of `J`.
      obtain ⟨hxJ, hxc⟩ := Finset.mem_filter.1 hx
      have hsing : J.filter (· ∈ Ioc (u i) (u (i + 1))) = {x} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦
          hone i hi y (Finset.mem_filter.1 hy).1 x hxJ (Finset.mem_filter.1 hy).2 hxc⟩
      rw [hsing, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one]
      nlinarith [hnear i hi x hxJ hxc, abs_nonneg (f (u (i + 1)) - f (u i))]
  rw [hu.sum_eq_sum_range_sum_filter_mem_Ioc hJ' a, ← Finset.sum_sub_distrib]
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum hcell
    _ = 3 * ε * ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| + η * J.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcard]
    _ ≤ _ := by gcongr

end Grid

/-- Near a time `x`, the product of the increments of càdlàg functions `f` and `g` over an
interval `(p, q]` containing `x` is close to the product of their jumps at `x`. -/
private theorem exists_pos_abs_sub_mul_sub_sub_lt (hf : IsCadlag f) (hg : IsCadlag g) (x : ℝ≥0)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ p q, p < x → x ≤ q → dist p q < r →
      |(f q - f p) * (g q - g p) - (f x - f.leftLim x) * (g x - g.leftLim x)| < η := by
  have hfr : Tendsto f (𝓝[≥] x) (𝓝 (f x)) :=
    continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous x)
  have hgr : Tendsto g (𝓝[≥] x) (𝓝 (g x)) :=
    continuousWithinAt_Ioi_iff_Ici.1 (hg.isRightContinuous x)
  have hlim : Tendsto (fun pq : ℝ≥0 × ℝ≥0 ↦ (f pq.2 - f pq.1) * (g pq.2 - g pq.1))
      (𝓝[<] x ×ˢ 𝓝[≥] x) (𝓝 ((f x - f.leftLim x) * (g x - g.leftLim x))) :=
    ((hfr.comp tendsto_snd).sub ((hf.tendsto_nhdsLT_leftLim x).comp tendsto_fst)).mul
      ((hgr.comp tendsto_snd).sub ((hg.tendsto_nhdsLT_leftLim x).comp tendsto_fst))
  obtain ⟨A, hA, B, hB, hAB⟩ :=
    eventually_prod_iff.1 (hlim.eventually (Metric.ball_mem_nhds _ hη))
  rw [eventually_nhdsWithin_iff] at hA hB
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 (hA.and hB)
  refine ⟨r, hr0, fun p q hpx hxq hpq ↦ ?_⟩
  have hp : dist p x < r :=
    (NNReal.dist_le_of_mem_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hpx.le, hxq⟩)).trans_lt hpq
  have hq : dist q x < r :=
    (NNReal.dist_le_of_mem_uIcc right_mem_uIcc (Icc_subset_uIcc ⟨hpx.le, hxq⟩)).trans_lt hpq
  rw [← Real.dist_eq]
  exact hAB ((hr hp).1 hpx) ((hr hq).2 hxq)

/-- If the jumps of `g` at the times of `(s, t]` outside a finite set `J` are at most `ε`, then
`∑_{x ∈ (s, t]} Δf(x) Δg(x)` is within `ε` times the variation of `f` of the sum over `J`. -/
private theorem abs_tsum_sub_sum_le (hfv : BoundedVariationOn f (Icc s t)) (hg : IsCadlag g)
    {ε : ℝ} (hε : 0 ≤ ε) {J : Finset ℝ≥0} (hJ : ∀ x ∈ J, x ∈ Ioc s t)
    (hsmall : ∀ x ∈ Ioc s t, x ∉ J → |g x - g.leftLim x| ≤ ε) :
    |∑' x : Ioc s t, (f x - f.leftLim x) * (g x - g.leftLim x) -
        ∑ x ∈ J, (f x - f.leftLim x) * (g x - g.leftLim x)| ≤
      ε * (eVariationOn f (Icc s t)).toReal := by
  set a : ℝ≥0 → ℝ := fun x ↦ (f x - f.leftLim x) * (g x - g.leftLim x)
  set F : ℝ≥0 → ℝ := (Ioc s t).indicator fun x ↦ dist (f x) (f.leftLim x)
  have hF : Summable F := summable_subtype_iff_indicator.1 hfv.summable_dist_leftLim
  have hFle : ∑' x, F x ≤ (eVariationOn f (Icc s t)).toReal := by
    rw [← tsum_subtype]
    exact hfv.tsum_dist_leftLim_le
  have hA : Summable ((Ioc s t).indicator a) :=
    summable_subtype_iff_indicator.1 (hfv.summable_abs_sub_leftLim_mul_sub_leftLim hg).of_abs
  have hJs : Summable ((J : Set ℝ≥0).indicator a) :=
    summable_of_ne_finset_zero fun x hx ↦ indicator_of_notMem (Finset.mem_coe.not.2 hx) _
  have hd (x : ℝ≥0) : |(Ioc s t).indicator a x - (J : Set ℝ≥0).indicator a x| ≤ ε * F x := by
    by_cases hxJ : x ∈ J
    · rw [indicator_of_mem (hJ x hxJ), indicator_of_mem (Finset.mem_coe.2 hxJ), sub_self,
        abs_zero]
      exact mul_nonneg hε (indicator_nonneg (fun _ _ ↦ dist_nonneg) x)
    rw [indicator_of_notMem (Finset.mem_coe.not.2 hxJ), sub_zero]
    by_cases hx : x ∈ Ioc s t
    · simp only [F, a, indicator_of_mem hx, abs_mul, Real.dist_eq]
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hsmall x hx hxJ) (abs_nonneg _)
    · simp only [F, indicator_of_notMem hx, abs_zero, mul_zero, le_refl]
  have hsub : ∑' x : Ioc s t, (f x - f.leftLim x) * (g x - g.leftLim x) =
      ∑' x, (Ioc s t).indicator a x := tsum_subtype (Ioc s t) a
  rw [hsub, sum_eq_tsum_indicator a J, ← hA.tsum_sub hJs, ← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded (hF.hasSum.mul_left ε) fun x ↦
    (Real.norm_eq_abs _).trans_le (hd x)).trans (mul_le_mul_of_nonneg_left hFle hε)

/-- The estimate behind `tendsto_sum_sub_mul_sub_of_isCadlag`. If the jumps of `g` at the times of
`(s, t]` outside a finite set `J ⊆ (s, t]` are at most `ε`, then along grids whose mesh tends to
zero the covariation sums are eventually within `3 ε V + η #J` of `∑_{x ∈ J} Δf(x) Δg(x)`, for
every `η > 0`, where `V` is the variation of `f` on `[s, t]`. -/
private theorem eventually_abs_sum_sub_mul_sub_sub_sum_le (hfv : BoundedVariationOn f (Icc s t))
    (hf : IsCadlag f) (hg : IsCadlag g) {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {u : ι → ℕ → ℝ≥0} {mesh : ι → ℝ} (hu : ∀ k, MonotoneOn (u k) (Iic (n k)))
    (hs : ∀ k, u k 0 = s) (ht : ∀ k, u k (n k) = t)
    (hmesh : ∀ k i, i < n k → dist (u k (i + 1)) (u k i) ≤ mesh k)
    (hlim : Tendsto mesh l (𝓝 0)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {J : Finset ℝ≥0}
    (hJ : ∀ x ∈ J, x ∈ Ioc s t) (hsmall : ∀ x ∈ Ioc s t, x ∉ J → |g x - g.leftLim x| ≤ ε) :
    ∀ᶠ k in l, |∑ i ∈ Finset.range (n k),
        (f (u k (i + 1)) - f (u k i)) * (g (u k (i + 1)) - g (u k i)) -
          ∑ x ∈ J, (f x - f.leftLim x) * (g x - g.leftLim x)| ≤
      3 * ε * (eVariationOn f (Icc s t)).toReal + η * J.card := by
  obtain ⟨δ, hδ, hosc⟩ := hg.exists_pos_forall_dist_lt hε t
  choose! r hr0 hr using fun x ↦ exists_pos_abs_sub_mul_sub_sub_lt hf hg x hη
  -- Eventually the mesh is below `δ`, below every `r x`, and below every gap between points of
  -- `J`, so that each cell holds at most one point of `J`.
  have hev : ∀ᶠ k in l, mesh k < δ ∧ (∀ x ∈ J, mesh k < r x) ∧
      ∀ x ∈ J, ∀ y ∈ J, x ≠ y → mesh k < dist x y := by
    refine ((tendsto_order.1 hlim).2 δ hδ).and
      (((eventually_all_finset J).2 fun x _ ↦ (tendsto_order.1 hlim).2 _ (hr0 x)).and ?_)
    refine (eventually_all_finset J).2 fun x _ ↦ (eventually_all_finset J).2 fun y _ ↦ ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ h ↦ absurd hxy h
    · exact ((tendsto_order.1 hlim).2 _ (dist_pos.2 hxy)).mono fun _ h _ ↦ h
  filter_upwards [hev] with k ⟨hkδ, hkr, hkJ⟩
  have hmem (i : ℕ) (hi : i ≤ n k) : u k i ∈ Icc s t :=
    hs k ▸ ht k ▸ ((hu k).mono Icc_subset_Iic_self).mapsTo_Icc ⟨Nat.zero_le i, hi⟩
  have hdist (i : ℕ) (hi : i < n k) : dist (u k i) (u k (i + 1)) ≤ mesh k := by
    rw [dist_comm]
    exact hmesh k i hi
  refine abs_sum_sub_mul_sub_sub_sum_le hfv (hu k) (hs k) (ht k) hJ _ hε.le
    (fun i hi x hx y hy hxc hyc ↦ ?_) (fun i hi hfree ↦ ?_)
    (fun i hi x hx hxc ↦ (hr x _ _ hxc.1 hxc.2 ((hdist i hi).trans_lt (hkr x hx))).le)
  · by_contra hxy
    exact not_lt.2 ((NNReal.dist_le_of_mem_uIcc (Icc_subset_uIcc (Ioc_subset_Icc_self hxc))
      (Icc_subset_uIcc (Ioc_subset_Icc_self hyc))).trans (hdist i hi)) (hkJ x hx y hy hxy)
  · rw [abs_sub_comm, ← Real.dist_eq]
    refine (hosc _ _ (hu k (mem_Iic.2 hi.le) (mem_Iic.2 hi) (Nat.le_succ i)) (hmem (i + 1) hi).2
      ((hdist i hi).trans_lt hkδ) fun x hx ↦ ?_).le
    rw [dist_comm, Real.dist_eq]
    by_cases hxJ : x ∈ J
    · exact absurd hx (hfree x hxJ)
    · exact hsmall x ⟨(hmem i hi.le).1.trans_lt hx.1, hx.2.trans (hmem (i + 1) hi).2⟩ hxJ

/-- **Covariation of càdlàg paths along grids.** Let `f` and `g` be càdlàg with `f` of bounded
variation on `[s, t]`. Along any family of monotone grids `u k 0 = s ≤ ⋯ ≤ u k (n k) = t` whose
mesh tends to zero, the sums of the products of the increments of `f` and `g` converge to the sum
of the products of their jumps over `(s, t]`. -/
theorem tendsto_sum_sub_mul_sub_of_isCadlag (hfv : BoundedVariationOn f (Icc s t))
    (hf : IsCadlag f) (hg : IsCadlag g) {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {u : ι → ℕ → ℝ≥0} {mesh : ι → ℝ} (hu : ∀ k, MonotoneOn (u k) (Iic (n k)))
    (hs : ∀ k, u k 0 = s) (ht : ∀ k, u k (n k) = t)
    (hmesh : ∀ k i, i < n k → dist (u k (i + 1)) (u k i) ≤ mesh k)
    (hlim : Tendsto mesh l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k),
        (f (u k (i + 1)) - f (u k i)) * (g (u k (i + 1)) - g (u k i))) l
      (𝓝 (∑' x : Ioc s t, (f x - f.leftLim x) * (g x - g.leftLim x))) := by
  classical
  set V := (eVariationOn f (Icc s t)).toReal
  rw [Metric.tendsto_nhds]
  intro e he
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set ε := e / (4 * V + 2)
  have hε : 0 < ε := by positivity
  have hεe : ε * (4 * V + 2) = e := div_mul_cancel₀ e (by positivity)
  -- The jumps of `g` in `(s, t]` larger than `ε`.
  set J := (hg.finite_setOf_dist_leftLim_gt hε t).toFinset.filter (s < ·)
  have hJ (x : ℝ≥0) (hx : x ∈ J) : x ∈ Ioc s t := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    exact ⟨hx.2, hx.1.1⟩
  have hsmall (x : ℝ≥0) (hx : x ∈ Ioc s t) (hxJ : x ∉ J) : |g x - g.leftLim x| ≤ ε := by
    rw [abs_sub_comm, ← Real.dist_eq]
    by_contra h
    exact hxJ (by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨hx.2, not_le.1 h⟩, hx.1⟩)
  set η := ε / (J.card + 1)
  have hηJ : η * J.card ≤ ε := by
    have hc : (J.card : ℝ) / (J.card + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc η * J.card = ε * (J.card / (J.card + 1)) := by ring
      _ ≤ ε * 1 := by gcongr
      _ = ε := mul_one ε
  have htail := abs_tsum_sub_sum_le hfv hg hε.le hJ hsmall
  rw [abs_sub_comm] at htail
  filter_upwards [eventually_abs_sum_sub_mul_sub_sub_sum_le hfv hf hg hu hs ht hmesh hlim hε
    (by positivity : 0 < η) hJ hsmall] with k hk
  rw [Real.dist_eq]
  calc _ ≤ _ := abs_sub_le _ (∑ x ∈ J, (f x - f.leftLim x) * (g x - g.leftLim x)) _
    _ ≤ 3 * ε * V + η * J.card + ε * V := by gcongr
    _ < e := by nlinarith [hV, hε, hηJ, hεe]

/-- **Covariation of càdlàg paths along uniform grids.** Let `f` and `g` be càdlàg with `f` of
bounded variation on `[s, t]`. With `tₖ = s + k (t - s) / (n + 1)`, the sums
`∑_{k ≤ n} (f(tₖ₊₁) - f(tₖ)) (g(tₖ₊₁) - g(tₖ))` converge to `∑_{u ∈ (s, t]} Δf(u) Δg(u)` as
`n → ∞`. -/
theorem tendsto_sum_mul_grid (hfv : BoundedVariationOn f (Icc s t)) (hf : IsCadlag f)
    (hg : IsCadlag g) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) - f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
          (g (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
            g (s + ((k : ℝ≥0) / (n + 1)) * (t - s))))
      atTop (𝓝 (∑' u : Ioc s t, (f u - f.leftLim u) * (g u - g.leftLim u))) := by
  rcases lt_or_ge t s with hts | hst
  · -- For `t < s` every grid point is `s` and `(s, t]` is empty.
    have : IsEmpty (Ioc s t) := ⟨fun x ↦ (x.property.1.trans_le x.property.2).not_gt hts⟩
    simp [tsub_eq_zero_of_le hts.le]
  set grid : ℕ → ℕ → ℝ≥0 := fun n k ↦ s + ((k : ℝ≥0) / (n + 1)) * (t - s)
  have hgrid (n k : ℕ) : grid n (k + 1) = s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s) := by
    simp [grid]
  have hdist (n k : ℕ) : dist (grid n (k + 1)) (grid n k) = ((t - s : ℝ≥0) : ℝ) / (n + 1) := by
    rw [NNReal.dist_eq]
    simp only [grid, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    rw [show ∀ a b c d : ℝ, a + b * c - (a + d * c) = (b - d) * c by intros; ring,
      show ((k : ℝ) + 1) / (n + 1) - k / (n + 1) = 1 / (n + 1) by field_simp; ring,
      abs_of_nonneg (by positivity)]
    ring
  have hmono (n : ℕ) : MonotoneOn (grid n) (Iic (n + 1)) := fun i _ j _ hij ↦ by
    simp only [grid]
    gcongr
  have hlim : Tendsto (fun n : ℕ ↦ ((t - s : ℝ≥0) : ℝ) / (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((t - s : ℝ≥0) : ℝ)
  have h := hfv.tendsto_sum_sub_mul_sub_of_isCadlag hf hg (n := fun n ↦ n + 1) (u := grid)
    hmono (fun n ↦ by simp [grid]) (fun n ↦ by
      simp only [grid, Nat.cast_add, Nat.cast_one]
      rw [div_self (by positivity), one_mul, add_tsub_cancel_of_le hst])
    (fun n k _ ↦ (hdist n k).le) hlim
  simpa only [hgrid] using h

end BoundedVariationOn

namespace TauCeti

/-- If the increment of `f` over every cell of a uniform grid of `[s, t]` is `0` or `1`, the squared
increments add up to `f t - f s`. -/
theorem sum_mul_self_grid_eq {R : Type*} [Ring R] {f : ℝ≥0 → R} {s t : ℝ≥0}
    (hst : s ≤ t) (n : ℕ)
    (h : ∀ k ≤ n, f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
        f (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) = 0 ∨
      f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
        f (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) = 1) :
    ∑ k ∈ Finset.range (n + 1),
      (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) - f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
        (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
          f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) = f t - f s := by
  -- Every increment is equal to its square, and the sum of the increments telescopes.
  have hsq (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) - f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) *
        (f (s + ((k + 1 : ℝ≥0) / (n + 1)) * (t - s)) -
          f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))) =
      f (s + (((k + 1 : ℕ) : ℝ≥0) / (n + 1)) * (t - s)) -
        f (s + ((k : ℝ≥0) / (n + 1)) * (t - s)) := by
    push_cast
    rcases h k (Finset.mem_range_succ_iff.1 hk) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hsq, Finset.sum_range_sub fun k : ℕ ↦
    f (s + ((k : ℝ≥0) / (n + 1)) * (t - s))]
  simp [add_tsub_cancel_of_le hst]

end TauCeti
