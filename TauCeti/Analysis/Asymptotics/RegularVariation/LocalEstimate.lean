/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import TauCeti.Analysis.Asymptotics.LittleODiv
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Normed.Module.Dilation

/-!
# Exchanging time and space in a local estimate at a regularly varying scale

Let `p k n` be real numbers indexed by a starting point `k` and a time `n`, with `p k n = 0` for
`n < k`. An example is the probability that a random walk with drift `-v < 0`, with integer steps
that are at least `-1`, started at `k`, is at `0` for the first time at time `n`. Local limit
theorems for the walk at time `n` give an estimate: for every `ε > 0`,

`|(a n / d) · n · p k n - k g((v n - k) / a n)| ≤ ε k` for all large `n`, uniformly in `k`,

where `d` is a constant, `a` is a regularly varying sequence of index `ρ > -1`, with `a n = o(n)`,
and `g` is a continuous function that tends to `0` at infinity. In the limit `n → ∞` the time is
fixed and the starting point varies. This file exchanges the two: as `k → ∞`, uniformly in `n`,

`(a k / d) · p k n - v ^ (1 + ρ) g(v ^ (1 + ρ) (n - k / v) / a k) → 0`.

If `g` is a probability density, then so is `x ↦ v ^ (1 + ρ) g(v ^ (1 + ρ) x)`. So the times are
concentrated around `k / v`, at the scale `a k`, with a limit density of the same type as `g`.

## Proof

The times `n` with `v n / k` close to `1` satisfy `a n / a k → v ^ (-ρ)`, since `a` is regularly
varying, so the arguments of `g` in the two estimates have a ratio close to `1`. For the other
times, `|v n - k|` is at least of the order of `k`, so `g` is small in the second estimate. If
moreover `n ≥ k`, then `|v n - k|` is of the order of `n`, so `g` is small in the first estimate
too, and the factor `(a k / a n) (k / n)` between the two estimates is bounded, by Potter's bounds
and since `ρ > -1`. If `n < k`, then `p k n = 0` by assumption.

## Main results

* `TauCeti.IsRegularlyVarying.eventually_forall_abs_mul_sub_rpow_mul_le`: the estimate as `k → ∞`.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace TauCeti

variable {ρ v d : ℝ} {a : ℕ → ℝ} {g : ℝ → ℝ} {p : ℕ → ℕ → ℝ} {Q : ℕ → ℕ → Prop}

/-- If `a n = o(n)` is regularly varying, then `n / |a n| → ∞`. -/
private theorem IsRegularlyVarying.tendsto_norm_natCast_div_atTop
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hao : a =o[atTop] fun n ↦ (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ ‖(n : ℝ) / a n‖) atTop atTop := by
  refine tendsto_norm_atTop_iff_cobounded.2 (hao.tendsto_div_cobounded ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h.eventually_pos] with n hn
  rw [Nat.ceil_natCast] at hn
  exact hn.ne'

/-- The times close to `k / v`: if `v n / k → 1`, then the estimate at time `n` gives the one at the
starting point `k`. -/
private theorem IsRegularlyVarying.tendsto_mul_sub_of_tendsto_div
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hv : 0 < v) (hg : Continuous g)
    (hg0 : Tendsto g (cocompact ℝ) (𝓝 0)) {ι : Type*} {l : Filter ι} {k n : ι → ℕ} {q : ι → ℝ}
    (hk : Tendsto k l atTop) (hkn : Tendsto (fun i ↦ v * n i / k i) l (𝓝 1))
    (hq : Tendsto (fun i ↦ a (n i) * n i * q i / k i - g ((v * n i - k i) / a (n i))) l (𝓝 0)) :
    Tendsto (fun i ↦ a (k i) * q i - v ^ (1 + ρ) * g (v ^ (1 + ρ) * ((n i - k i / v) / a (k i))))
      l (𝓝 0) := by
  have hnk : Tendsto (fun i ↦ (n i : ℝ) / k i) l (𝓝 v⁻¹) := by
    simpa [mul_div_assoc, hv.ne'] using hkn.const_mul v⁻¹
  have hkn' : Tendsto (fun i ↦ (k i : ℝ) / n i) l (𝓝 v) := by
    simpa using hnk.inv₀ (inv_ne_zero hv.ne')
  have ha : Tendsto (fun i ↦ a (n i) / a (k i)) l (𝓝 (v ^ ρ)⁻¹) := by
    simpa only [Real.inv_rpow hv.le] using
      h.tendsto_div_of_natCeil (.inl (inv_ne_zero hv.ne')) hk hnk
  have hvρ : v ^ ρ ≠ 0 := by positivity
  -- The ratio of the two arguments of `g` tends to `1`.
  have hr : Tendsto (fun i ↦ v ^ ρ * (a (n i) / a (k i))) l (𝓝 1) := by
    simpa only [mul_inv_cancel₀ hvρ] using ha.const_mul (v ^ ρ)
  have hgz := hg.tendsto_comp_smul_sub_comp hg0 hr fun i ↦ (v * n i - k i) / a (n i)
  -- The ratio of the two factors tends to `v ^ (1 + ρ)`.
  have hc : Tendsto (fun i ↦ a (k i) / a (n i) * (k i / n i)) l (𝓝 (v ^ (1 + ρ))) := by
    simpa only [inv_div, inv_inv, ← Real.rpow_add_one hv.ne', add_comm ρ] using
      (ha.inv₀ (inv_ne_zero hvρ)).mul hkn'
  have hgb : IsBoundedUnder (· ≤ ·) l (norm ∘ fun i ↦ g ((v * n i - k i) / a (n i))) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (hg0.isCompact_insert_range_of_cocompact hg).isBounded
    exact isBoundedUnder_of ⟨C, fun i ↦ hC _ (Set.mem_insert_of_mem _ (Set.mem_range_self _))⟩
  have h1 := (hc.mul hq).add ((tendsto_sub_nhds_zero_iff.2 hc).zero_mul_isBoundedUnder_le hgb)
  have h2 := h1.sub (hgz.const_mul (v ^ (1 + ρ)))
  simp only [mul_zero, add_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0,
    ha.eventually_ne (inv_ne_zero hvρ),
    hnk.eventually_ne (inv_ne_zero hv.ne')] with i hki hai hni
  have hk0 : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hki.ne'
  have ha1 : a (n i) ≠ 0 := fun h ↦ hai (by simp [h])
  have ha2 : a (k i) ≠ 0 := fun h ↦ hai (by simp [h])
  have hn0 : (n i : ℝ) ≠ 0 := fun h ↦ hni (by simp [h])
  have hw : v ^ (1 + ρ) * ((n i - k i / v) / a (k i)) =
      (v ^ ρ * (a (n i) / a (k i))) • ((v * n i - k i) / a (n i)) := by
    rw [Real.rpow_add hv, Real.rpow_one, smul_eq_mul]
    field_simp
  rw [hw]
  have : a (k i) / a (n i) * (k i / n i) * (a (n i) * n i * q i / k i) = a (k i) * q i := by
    field_simp
  linear_combination this

/-- The arguments of `g` away from `k / v`: if `a n = o(n)`, `k → ∞` and `|v n / k - 1| ≥ δ > 0`,
then `|v ^ (1 + ρ) (n - k / v) / a k| → ∞`. -/
private theorem IsRegularlyVarying.tendsto_mul_cocompact_of_le_abs
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hao : a =o[atTop] fun n ↦ (n : ℝ)) (hv : 0 < v)
    {ι : Type*} {l : Filter ι} {k n : ι → ℕ} (hk : Tendsto k l atTop) {δ : ℝ} (hδ : 0 < δ)
    (hkn : ∀ᶠ i in l, δ ≤ |v * n i / k i - 1|) :
    Tendsto (fun i ↦ v ^ (1 + ρ) * ((n i - k i / v) / a (k i))) l (cocompact ℝ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_ (((h.tendsto_norm_natCast_div_atTop hao).comp
    hk).const_mul_atTop (by positivity : 0 < v ^ ρ * δ))
  filter_upwards [hkn, hk.eventually_ne_atTop 0] with i hi hki
  have hk0 : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hki
  have hsplit : v ^ (1 + ρ) * ((n i - k i / v) / a (k i)) =
      v ^ ρ * (v * n i / k i - 1) * (k i / a (k i)) := by
    rw [Real.rpow_add hv, Real.rpow_one]
    field_simp
  rw [hsplit, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ v ^ ρ),
    Real.norm_eq_abs (v * n i / k i - 1)]
  exact mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)

/-- For a regularly varying sequence `a` of index `ρ > -1`, the numbers `(a k / a n) (k / n)` with
`k ≤ n` are bounded. This follows from Potter's bounds. -/
private theorem IsRegularlyVarying.exists_forall_abs_div_mul_div_le
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : -1 < ρ) :
    ∃ C, ∀ k n : ℕ, k ≤ n → ‖a k / a n * (k / n)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.exists_forall_abs_div_le_of_natCeil (ε := (1 + ρ) / 2) (by linarith)
  refine ⟨C, fun k n hkn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hC0.le
  have hn : 0 < n := hk.trans_le hkn
  have hx0 : (0 : ℝ) < k / n := by positivity
  have hx1 : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 hkn) (Nat.cast_nonneg _)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hx0.le]
  calc _ ≤ C * max (((k : ℝ) / n) ^ (ρ + (1 + ρ) / 2)) (((k : ℝ) / n) ^ (ρ - (1 + ρ) / 2)) *
        (k / n) := by
        gcongr
        exact hC _ _ hk.ne' hn.ne'
    _ = C * max (((k : ℝ) / n) ^ (ρ + (1 + ρ) / 2 + 1))
        (((k : ℝ) / n) ^ (ρ - (1 + ρ) / 2 + 1)) := by
        rw [mul_assoc, max_mul_of_nonneg _ _ hx0.le, Real.rpow_add_one hx0.ne',
          Real.rpow_add_one hx0.ne']
    _ ≤ C * 1 := by
        gcongr
        exact max_le (Real.rpow_le_one hx0.le hx1 (by linarith))
          (Real.rpow_le_one hx0.le hx1 (by linarith))
    _ = C := mul_one C

/-- The times `n ≥ k` away from `k / v`: let `a n = o(n)` be regularly varying of index `ρ > -1`. If
`k → ∞` and `|v n / k - 1| ≥ δ > 0`, then the estimate of `q` at time `n` gives `a k · q → 0`. -/
private theorem IsRegularlyVarying.tendsto_mul_zero_of_le_abs
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : -1 < ρ)
    (hao : a =o[atTop] fun n ↦ (n : ℝ)) (hv : 0 < v)
    (hg0 : Tendsto g (cocompact ℝ) (𝓝 0)) {ι : Type*} {l : Filter ι} {k n : ι → ℕ} {q : ι → ℝ}
    (hk : Tendsto k l atTop) (hle : ∀ᶠ i in l, k i ≤ n i) {δ : ℝ} (hδ : 0 < δ)
    (hkn : ∀ᶠ i in l, δ ≤ |v * n i / k i - 1|)
    (hq : Tendsto (fun i ↦ a (n i) * n i * q i / k i - g ((v * n i - k i) / a (n i))) l (𝓝 0)) :
    Tendsto (fun i ↦ a (k i) * q i) l (𝓝 0) := by
  have hn : Tendsto n l atTop := tendsto_atTop_mono' l hle hk
  -- `|v n - k|` is at least of the order of `n`, and `a n = o(n)`.
  have hz : Tendsto (fun i ↦ (v * n i - k i) / a (n i)) l (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hna : Tendsto (fun i ↦ ‖(n i : ℝ) / a (n i)‖) l atTop :=
      (h.tendsto_norm_natCast_div_atTop hao).comp hn
    refine tendsto_atTop_mono' l ?_ (hna.const_mul_atTop (by positivity : 0 < min δ 1 * (v / 2)))
    filter_upwards [hle, hkn, hk.eventually_gt_atTop 0] with i hi hδi hki
    have hk0 : (0 : ℝ) < k i := Nat.cast_pos.2 hki
    have hkn : (k i : ℝ) ≤ n i := Nat.cast_le.2 hi
    have hn0 := hk0.trans_le hkn
    rw [norm_div, norm_div, Real.norm_natCast, mul_div_assoc']
    gcongr
    rw [Real.norm_eq_abs]
    rcases le_total (v * n i) (2 * k i) with h2 | h2
    · calc min δ 1 * (v / 2) * n i = min δ 1 * (v * n i / 2) := by ring
        _ ≤ δ * k i := by gcongr; exacts [min_le_left _ _, by linarith]
        _ ≤ |v * n i / k i - 1| * k i := by gcongr
        _ = |(v * n i / k i - 1) * k i| := by rw [abs_mul, abs_of_pos hk0]
        _ = |v * n i - k i| := by
          congr 1
          field_simp
    · calc min δ 1 * (v / 2) * n i ≤ 1 * (v / 2) * n i := by gcongr; exact min_le_right _ _
        _ ≤ v * n i - k i := by linarith
        _ ≤ _ := le_abs_self _
  have hgz := hq.add (hg0.comp hz)
  simp only [Function.comp_apply, sub_add_cancel, add_zero] at hgz
  obtain ⟨C, hC⟩ := h.exists_forall_abs_div_mul_div_le hρ
  refine (hgz.zero_mul_isBoundedUnder_le (g := fun i ↦ a (k i) / a (n i) * (k i / n i))
    (isBoundedUnder_of_eventually_le (hle.mono fun i hi ↦ hC _ _ hi))).congr' ?_
  filter_upwards [hle, hk.eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.comp hn).eventually h.eventually_pos] with i hi hki hai
  have hn0 : 0 < n i := hki.trans_le hi
  rw [Function.comp_apply, Nat.ceil_natCast] at hai
  field_simp

/-- **Exchanging time and space in a local estimate.** Let `a n = o(n)` be a regularly varying
sequence of index `ρ > -1`, let `v > 0`, and let `g` be a continuous function that tends to `0` at
infinity. Let `d` be a constant, and let `p k n` be real numbers such that, for every `ε > 0`, for
all large `n` and all `k`, `|(a n / d) · n · p k n - k g((v n - k) / a n)| ≤ ε k`. Suppose that
`p k n = 0` for `n < k`. Then, as `k → ∞`, uniformly in `n`,
`(a k / d) · p k n - v ^ (1 + ρ) g(v ^ (1 + ρ) (n - k / v) / a k) → 0`. The hypotheses and the
conclusion can be restricted to the pairs `(k, n)` with `Q k n`, such as a congruence between `n`
and `k`. -/
theorem IsRegularlyVarying.eventually_forall_abs_mul_sub_rpow_mul_le
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : -1 < ρ)
    (hao : a =o[atTop] fun n ↦ (n : ℝ)) (hv : 0 < v) (hg : Continuous g)
    (hg0 : Tendsto g (cocompact ℝ) (𝓝 0)) (hp0 : ∀ k n, Q k n → n < k → p k n = 0)
    (hp : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Q k n →
      |a n / d * n * p k n - k * g ((v * n - k) / a n)| ≤ ε * k) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, Q k n →
      |a k / d * p k n - v ^ (1 + ρ) * g (v ^ (1 + ρ) * ((n - k / v) / a k))| ≤ ε := by
  -- Let `(k, n)` run through the admissible pairs, with `k → ∞`.
  set l : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 {x : ℕ × ℕ | Q x.1 x.2} with hl
  suffices hlim : Tendsto (fun x : ℕ × ℕ ↦ a x.1 * (p x.1 x.2 / d) -
      v ^ (1 + ρ) * g (v ^ (1 + ρ) * ((x.2 - x.1 / v) / a x.1))) l (𝓝 0) by
    intro ε hε
    have := hlim.abs.eventually_le_const (by simpa using hε)
    rw [hl, eventually_inf_principal, eventually_comap] at this
    refine this.mono fun k hk n hn ↦ ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact hk (k, n) rfl hn
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  have hk : Tendsto Prod.fst (U : Filter (ℕ × ℕ)) atTop :=
    tendsto_comap.mono_left (hU.trans inf_le_left)
  have hQ : ∀ᶠ x : ℕ × ℕ in U, Q x.1 x.2 := (hU.trans inf_le_right) (mem_principal_self _)
  have hq (hn : Tendsto Prod.snd (U : Filter (ℕ × ℕ)) atTop) : Tendsto (fun x : ℕ × ℕ ↦
      a x.2 * x.2 * (p x.1 x.2 / d) / x.1 - g ((v * x.2 - x.1) / a x.2)) U (𝓝 0) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
    filter_upwards [hn.eventually (hp ε hε), hQ, hk.eventually_gt_atTop 0] with x hx hQx hkx
    have hk0 : (0 : ℝ) < x.1 := Nat.cast_pos.2 hkx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, div_sub' hk0.ne', abs_div, abs_of_pos hk0,
      div_le_iff₀ hk0]
    convert hx _ hQx using 3
    ring
  by_cases hnear : Tendsto (fun x : ℕ × ℕ ↦ v * x.2 / x.1) U (𝓝 1)
  · refine h.tendsto_mul_sub_of_tendsto_div hv hg hg0 hk hnear (hq ?_)
    have hk' := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hk
    refine tendsto_natCast_atTop_iff.1 ((tendsto_const_mul_atTop_of_pos hv).1 <|
      (hnear.pos_mul_atTop one_pos hk').congr' ?_)
    filter_upwards [hk.eventually_ne_atTop 0] with x hx
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hx)
  · obtain ⟨δ, hδ, hfar⟩ : ∃ δ > 0, ∀ᶠ x : ℕ × ℕ in U, δ ≤ |v * x.2 / x.1 - 1| := by
      simpa only [Metric.tendsto_nhds, not_forall, ← Ultrafilter.eventually_not, not_lt,
        Real.dist_eq, exists_prop] using hnear
    have hzero : Tendsto (fun x : ℕ × ℕ ↦ a x.1 * (p x.1 x.2 / d)) U (𝓝 0) := by
      rcases U.eventually_or.1 (Eventually.of_forall fun x : ℕ × ℕ ↦ lt_or_ge x.2 x.1)
        with hlt | hle
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlt, hQ] with x hx hQx
        rw [hp0 _ _ hQx hx, zero_div, mul_zero]
      · exact h.tendsto_mul_zero_of_le_abs hρ hao hv hg0 hk hle hδ hfar
          (hq (tendsto_atTop_mono' _ hle hk))
    have hw := h.tendsto_mul_cocompact_of_le_abs hao hv hk hδ hfar
    simpa using hzero.sub ((hg0.comp hw).const_mul (v ^ (1 + ρ)))

end TauCeti
