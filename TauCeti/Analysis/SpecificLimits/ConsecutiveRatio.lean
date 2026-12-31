/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Sequences whose consecutive ratios converge

Let `u` be a sequence with `u (k + 1) / u k → l` and `l ≠ 0`. Then `u` has the same behaviour under
every fixed shift: `u (k + m) / u k → l ^ m` and `u (k - m) / u k → (l ^ m)⁻¹`. Consequently, for
a sequence `a` and a fixed finite set `s` of indices, the sum of the terms with `j ∈ s` of the
convolution `∑ⱼ a j * u (k - j)`, divided by `u k`, tends to `∑_{j ∈ s} a j / l ^ j`.

For `l = 1` these are the basic estimates for long-tailed sequences. They compare the ends of a
convolution with one of its factors.

## Main results

* `Filter.Tendsto.apply_add_div_apply`: the limit of `u (k + m) / u k`, also for `l = 0` if `u` is
  eventually nonzero.
* `Filter.Tendsto.apply_sub_div_apply`: the limit of `u (k - m) / u k`.
* `Filter.Tendsto.apply_succ_div_apply_of_tendsto_div`: two sequences whose quotient has a nonzero
  limit have the same limit of consecutive ratios.
* `Filter.Tendsto.sum_mul_apply_sub_div_apply`: the limit of `(∑_{j ∈ s} a j * u (k - j)) / u k`.
* `Filter.Tendsto.sum_mul_apply_sub_div_apply_of_tendsto_div`: the same for
  `(∑_{j ∈ s} a j * v (k - j)) / u k`, where `v k / u k` converges.
* `TauCeti.exists_tendsto_atTop_tendsto_mul_nhds_one`: a sequence `B → ∞` with consecutive ratio
  `B (n + 1) / B n → 1` can be inverted along any `u j → 0⁺`; there is `nidx : ι → ℕ` with
  `nidx → ∞` and `B (nidx j) * u j → 1`.
-/

public section

open Filter Finset Topology

namespace Filter.Tendsto

section GroupWithZero

variable {𝕜 : Type*} [GroupWithZero 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]
  {u : ℕ → 𝕜} {l : 𝕜}

/-- If the consecutive ratios `u (k + 1) / u k` of an eventually nonzero sequence tend to `l`, then
`u (k + m) / u k` tends to `l ^ m` for every fixed `m`. If the limit `l` is nonzero (and points are
closed), then `u` is eventually nonzero, by the convention `x / 0 = 0`. For `l = 0` this has to be
assumed, since the terms of `u` can vanish at every second index. -/
theorem apply_add_div_apply (hu : Tendsto (fun k ↦ u (k + 1) / u k) atTop (𝓝 l))
    (hne : ∀ᶠ k in atTop, u k ≠ 0) (m : ℕ) :
    Tendsto (fun k ↦ u (k + m) / u k) atTop (𝓝 (l ^ m)) := by
  induction m with
  | zero => exact tendsto_const_nhds.congr' (hne.mono fun k hk ↦ by simp [hk])
  | succ m ih =>
    rw [pow_succ']
    refine ((hu.comp (tendsto_add_atTop_nat m)).mul ih).congr' ?_
    filter_upwards [(tendsto_add_atTop_nat m).eventually hne] with k hk
    simp only [Function.comp_apply, div_mul_div_cancel₀ hk, add_assoc]

/-- If the consecutive ratios `u (k + 1) / u k` tend to `l ≠ 0`, then `u (k - m) / u k` tends to
`(l ^ m)⁻¹` for every fixed `m`. -/
theorem apply_sub_div_apply [T1Space 𝕜] [ContinuousInv₀ 𝕜]
    (hu : Tendsto (fun k ↦ u (k + 1) / u k) atTop (𝓝 l)) (hl : l ≠ 0) (m : ℕ) :
    Tendsto (fun k ↦ u (k - m) / u k) atTop (𝓝 (l ^ m)⁻¹) := by
  have hne : ∀ᶠ k in atTop, u k ≠ 0 := (hu.eventually_ne hl).mono fun k hk h0 ↦ hk (by simp [h0])
  refine (((apply_add_div_apply hu hne m).comp (tendsto_sub_atTop_nat m)).inv₀
    (pow_ne_zero m hl)).congr' ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  simp [Nat.sub_add_cancel hk]

/-- If the consecutive ratios `u (k + 1) / u k` tend to `l` and `v k / u k` tends to `b ≠ 0`, then
the consecutive ratios `v (k + 1) / v k` tend to `l` as well. The limit `l` can be zero. -/
theorem apply_succ_div_apply_of_tendsto_div {𝕜 : Type*} [CommGroupWithZero 𝕜] [TopologicalSpace 𝕜]
    [ContinuousMul 𝕜] [T1Space 𝕜] [ContinuousInv₀ 𝕜] {u v : ℕ → 𝕜} {l b : 𝕜}
    (hu : Tendsto (fun k ↦ u (k + 1) / u k) atTop (𝓝 l))
    (hv : Tendsto (fun k ↦ v k / u k) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun k ↦ v (k + 1) / v k) atTop (𝓝 l) := by
  have hne : ∀ᶠ k in atTop, u k ≠ 0 := (hv.eventually_ne hb).mono fun k hk h0 ↦ hk (by simp [h0])
  have hlim := ((hv.comp (tendsto_add_atTop_nat 1)).mul hu).mul (hv.inv₀ hb)
  rw [mul_right_comm, mul_inv_cancel₀ hb, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hne, (tendsto_add_atTop_nat 1).eventually hne] with k hk hk1
  simp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ hk1, inv_div, div_mul_div_cancel₀ hk]

end GroupWithZero

/-- **Finitely many terms of a convolution, with a second sequence.** If the consecutive ratios
`u (k + 1) / u k` tend to `l ≠ 0` and `v k / u k` tends to `b`, then the terms with `j ∈ s` of the
convolution `∑ⱼ a j * v (k - j)`, divided by `u k`, have the sum `∑_{j ∈ s} a j * b / l ^ j` in the
limit `k → ∞`, for every sequence `a` and every fixed finite set `s`. The limit `b` can be zero. -/
theorem sum_mul_apply_sub_div_apply_of_tendsto_div {𝕜 : Type*} [DivisionSemiring 𝕜]
    [TopologicalSpace 𝕜] [T1Space 𝕜] [IsTopologicalSemiring 𝕜] [ContinuousInv₀ 𝕜] {u v : ℕ → 𝕜}
    {l b : 𝕜} (hu : Tendsto (fun k ↦ u (k + 1) / u k) atTop (𝓝 l)) (hl : l ≠ 0)
    (hv : Tendsto (fun k ↦ v k / u k) atTop (𝓝 b)) (a : ℕ → 𝕜) (s : Finset ℕ) :
    Tendsto (fun k ↦ (∑ j ∈ s, a j * v (k - j)) / u k) atTop (𝓝 (∑ j ∈ s, a j * b / l ^ j)) := by
  have hne : ∀ᶠ k in atTop, u k ≠ 0 :=
    (hu.eventually_ne hl).mono fun k hk h0 ↦ hk (by simp [h0])
  simp_rw [Finset.sum_div, mul_div_assoc]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  have h : Tendsto (fun k ↦ (v (k - j) / u (k - j)) * (u (k - j) / u k))
      atTop (𝓝 (b * (l ^ j)⁻¹)) := by
    simpa only [Function.comp_apply] using
      (hv.comp (tendsto_sub_atTop_nat j)).mul (apply_sub_div_apply hu hl j)
  have hlim : Tendsto (fun k ↦ a j * ((v (k - j) / u (k - j)) * (u (k - j) / u k)))
      atTop (𝓝 (a j * (b / l ^ j))) := by
    have hEq : a j * (b * (l ^ j)⁻¹) = a j * (b / l ^ j) := by rw [div_eq_mul_inv]
    simpa only [hEq] using h.const_mul (a j)
  refine hlim.congr' ?_
  filter_upwards [(tendsto_sub_atTop_nat j).eventually hne] with k hk
  rw [div_mul_div_cancel₀ hk]

/-- **Finitely many terms of a convolution.** If the consecutive ratios `u (k + 1) / u k` tend to
`l ≠ 0`, then the terms with `j ∈ s` of the convolution `∑ⱼ a j * u (k - j)`, divided by `u k`, have
the sum `∑_{j ∈ s} a j / l ^ j` in the limit `k → ∞`, for every sequence `a` and every fixed finite
set `s`. For `s = range n` this is one end of the convolution. -/
theorem sum_mul_apply_sub_div_apply {𝕜 : Type*} [DivisionSemiring 𝕜] [TopologicalSpace 𝕜]
    [T1Space 𝕜] [IsTopologicalSemiring 𝕜] [ContinuousInv₀ 𝕜] {u : ℕ → 𝕜} {l : 𝕜}
    (hu : Tendsto (fun k ↦ u (k + 1) / u k) atTop (𝓝 l)) (hl : l ≠ 0) (a : ℕ → 𝕜)
    (s : Finset ℕ) :
    Tendsto (fun k ↦ (∑ j ∈ s, a j * u (k - j)) / u k) atTop (𝓝 (∑ j ∈ s, a j / l ^ j)) := by
  have h1 : Tendsto (fun k ↦ u k / u k) atTop (𝓝 1) := by
    simpa only [Nat.sub_zero, pow_zero, inv_one] using apply_sub_div_apply hu hl 0
  simpa only [mul_one] using sum_mul_apply_sub_div_apply_of_tendsto_div hu hl h1 a s

end Filter.Tendsto

namespace TauCeti

/-- If `B → ∞`, `B (n + 1) / B n → 1`, and `u j → 0⁺`, then there is `nidx : ι → ℕ` with
`nidx → ∞` along `l` and `B (nidx j) * u j → 1` along `l`. -/
theorem exists_tendsto_atTop_tendsto_mul_nhds_one {ι : Type*} {l : Filter ι} {B : ℕ → ℝ}
    (hBtop : Tendsto B atTop atTop)
    (hBratio : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1)) {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] (0 : ℝ))) : ∃ nidx : ι → ℕ, Tendsto nidx l atTop ∧
      Tendsto (fun j => B (nidx j) * u j) l (𝓝 1) := by
  classical
  -- Stage 1: replace `u` by a sequence positive at every index, without changing its limit.
  have hu_pos : ∀ᶠ j in l, 0 < u j := hu.eventually self_mem_nhdsWithin
  have hu0 : Tendsto u l (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  let u' : ι → ℝ := fun j => if 0 < u j then u j else 1
  have hu'_eq : ∀ᶠ j in l, u' j = u j := by
    filter_upwards [hu_pos] with j hj; simp [u', hj]
  have hu'_pos : ∀ j, 0 < u' j := by
    intro j; unfold u'; split_ifs with hj
    · exact hj
    · norm_num
  have hu'_tendsto0 : Tendsto u' l (𝓝 0) := hu0.congr' (hu'_eq.mono fun j hj => hj.symm)
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n := hBtop.eventually_gt_atTop 0
  have hexists : ∀ j : ι, ∃ n : ℕ, 1 ≤ B n * u' j := by
    intro j
    obtain ⟨n, hn⟩ := (hBtop.eventually (eventually_ge_atTop (1 / u' j))).exists
    refine ⟨n, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hn (hu'_pos j).le
    have h1 : (1 / u' j) * u' j = 1 := by field_simp [(hu'_pos j).ne']
    linarith
  -- Stage 2: choose the minimal index `nidx`, and show that it tends to infinity.
  let nidx : ι → ℕ := fun j => Nat.find (hexists j)
  have hspec : ∀ j : ι, 1 ≤ B (nidx j) * u' j := fun j => Nat.find_spec (hexists j)
  have hnidx_tendsto : Tendsto nidx l atTop := by
    rw [tendsto_atTop]; intro N
    have hfin : ∀ᶠ j in l, ∀ i ∈ Finset.range N, B i * u' j < 1 := by
      rw [Filter.eventually_all_finset]
      intro i _
      by_cases hBi : 0 < B i
      · have hsmall := hu'_tendsto0.eventually
          (Iio_mem_nhds (show (0 : ℝ) < 1 / B i by exact div_pos one_pos hBi))
        filter_upwards [hsmall] with j hj
        have h := mul_lt_mul_of_pos_right hj hBi
        have h1 : (1 / B i) * B i = 1 := by field_simp [hBi.ne']
        have h' : u' j * B i < 1 := by rwa [h1] at h
        simpa only [mul_comm] using h'
      · have hBneg : B i ≤ 0 := le_of_not_gt hBi
        filter_upwards with j
        have hprod : B i * u' j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hBneg (hu'_pos j).le
        linarith
    filter_upwards [hfin] with j hj
    by_contra hlt
    exact not_le_of_gt (hj (nidx j) (Finset.mem_range.mpr (not_le.mp hlt))) (hspec j)
  -- Stage 3: the ratio along the predecessor `nidx - 1` tends to `1`.
  have hnidx_pred_tendsto : Tendsto (fun j : ι => nidx j - 1) l atTop :=
    (tendsto_sub_atTop_nat 1).comp hnidx_tendsto
  have hBratio_pred : Tendsto (fun j : ι => B (nidx j) / B (nidx j - 1)) l (𝓝 1) := by
    have h := hBratio.comp hnidx_pred_tendsto
    refine h.congr' ?_
    filter_upwards [hnidx_tendsto.eventually_ge_atTop 1] with j hj
    have hsucc : nidx j - 1 + 1 = nidx j := Nat.sub_add_cancel hj
    simp only [Function.comp_apply, hsucc]
  -- Stage 4: use minimality of `nidx j` to squeeze `B (nidx j) * u' j` by the ratio.
  have hy_le : ∀ᶠ j : ι in l, B (nidx j) * u' j ≤ B (nidx j) / B (nidx j - 1) := by
    have hBcur_ev : ∀ᶠ j : ι in l, 0 < B (nidx j) := hnidx_tendsto.eventually hB
    have hBprev_ev : ∀ᶠ j : ι in l, 0 < B (nidx j - 1) :=
      hnidx_pred_tendsto.eventually hB
    filter_upwards [hnidx_tendsto.eventually_ge_atTop 1, hBcur_ev, hBprev_ev] with j hj hBcur hBprev
    have hlt : nidx j - 1 < nidx j := Nat.sub_one_lt (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hj))
    have hnot := Nat.find_min (hexists j) hlt
    have hprod_lt : B (nidx j - 1) * u' j < 1 := lt_of_not_ge hnot
    have hu_lt : u' j < (B (nidx j - 1))⁻¹ := by
      rw [inv_eq_one_div]; exact (lt_div_iff₀ hBprev).2 (by simpa [mul_comm] using hprod_lt)
    have hmul := mul_le_mul_of_nonneg_left hu_lt.le hBcur.le
    simpa only [div_eq_mul_inv] using hmul
  have hu'_lim : Tendsto (fun j : ι => B (nidx j) * u' j) l (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      hBratio_pred (Eventually.of_forall hspec) hy_le
  refine ⟨nidx, hnidx_tendsto, hu'_lim.congr' ?_⟩
  filter_upwards [hu'_eq] with j hj
  rw [hj]

end TauCeti
