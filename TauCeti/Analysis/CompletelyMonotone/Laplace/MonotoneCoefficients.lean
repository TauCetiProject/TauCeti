/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.MonotoneDensity
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.CompletelyMonotone.Laplace.PowerSeries
import TauCeti.Analysis.SpecificLimits.PartialSumSeries
import TauCeti.Order.Filter.AtTopBot.EventuallyMonotone

/-!
# The Tauberian theorem for power series with monotone coefficients

Let `∑ a n x ^ n` converge for `0 < x < 1`, and let `G` be regularly varying with index `ρ`, for
example `G y = y ^ ρ L y` with `L` slowly varying. Suppose that
`∑ a n x ^ n / G (1 / (1 - x)) → c` as `x ↑ 1`. If the coefficients `a n` are eventually monotone,
nondecreasing or nonincreasing, then

`n a n / G n → c / Γ(ρ)`,

that is, `a n / (n ^ (ρ - 1) L n) → c / Γ(ρ)`. The index `ρ` is any real number and the
coefficients may have any sign; at the poles `ρ = 0, -1, -2, …` of `Γ` the limit is `0`, in
accordance with Mathlib's value `Γ(ρ) = 0`. The function `G` need not be measurable.

## Proof

An eventually monotone sequence has eventually one sign; say `a n ≥ 0` for all large `n`.

For `c = 0` the partial sums up to `y` are `O(∑ a n (1 - 1 / y) ^ n)`, hence `o(G y)`
(`TauCeti.isBigO_sum_range_natFloor_tsum`).

For `c ≠ 0`, `G` is asymptotic to a multiple of the power series, so it may be assumed measurable.
For `ρ > 0`, finitely many coefficients do not matter, since `G → ∞`, so the
Hardy–Littlewood–Karamata theorem `TauCeti.IsRegularlyVarying.tendsto_tsum_mul_pow_div_iff` gives
`(a 0 + ⋯ + a ⌊y⌋) / G y → c / Γ(1 + ρ)`. This holds for every real `ρ`, by descent from `ρ + 1`
to `ρ`: the power series of the partial sums is `(∑ a n x ^ n) / (1 - x)`, and the partial sums are
eventually monotone, so they too have eventually one sign.

The passage from the partial sums to the terms, here and for `a` itself, is the monotone density
theorem `TauCeti.IsRegularlyVarying.tendsto_mul_natFloor_div`.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_sum_range_div_of_eventually_nonneg`: the Tauberian half of
  the Hardy–Littlewood–Karamata theorem, for eventually nonnegative coefficients and every real `ρ`.
* `TauCeti.IsRegularlyVarying.tendsto_natCast_mul_div_of_eventually_monotone`: the Tauberian theorem
  for eventually monotone coefficients.
* `TauCeti.tendsto_div_of_eventually_monotone`: the same for the normalisation `x ^ ρ L x`, with
  `L` slowly varying.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.13 and the paragraph after (75), p. 435.
* J. Korevaar, *Tauberian Theory: A Century of Developments*, Grundlehren der mathematischen
  Wissenschaften 329, Springer, 2004, Theorem IV.8.1, p. 193.
-/

public section

open Filter Real Set Topology

namespace TauCeti

variable {a : ℕ → ℝ} {ρ c : ℝ} {G : ℝ → ℝ}

/-- `ρ c / Γ(1 + ρ) = c / Γ(ρ)` for every real `ρ`; at the poles of `Γ` both sides are `0`. -/
private theorem mul_div_Gamma_one_add (ρ c : ℝ) : ρ * (c / Gamma (1 + ρ)) = c / Gamma ρ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · rw [add_comm, Gamma_add_one hρ, ← mul_div_assoc, mul_div_mul_left _ _ hρ]

/-- `1 / (1 - x) → ∞` as `x ↑ 1`. -/
private theorem tendsto_inv_one_sub : Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (𝓝[<] 1) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_sub_left (1 : ℝ)).tendsto' 1 0 (sub_self 1)).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.2 hx

/-- The substitution `x = 1 - 1 / y`. -/
private theorem tendsto_one_sub_inv : Tendsto (fun y : ℝ ↦ 1 - y⁻¹) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_inv_atTop_zero.const_sub (1 : ℝ), ?_⟩
  filter_upwards [eventually_gt_atTop 0] with y hy using sub_lt_self _ (inv_pos.2 hy)

/-- If `c ≠ 0`, then `G` is asymptotic to a measurable function, near `∞` a multiple of the power
series. -/
private theorem IsRegularlyVarying.exists_measurable_tendsto_div (hG : IsRegularlyVarying ρ G)
    (hc : c ≠ 0) (h : Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c)) :
    ∃ V : ℝ → ℝ, IsRegularlyVarying ρ V ∧ Measurable V ∧
      Tendsto (fun y ↦ V y / G y) atTop (𝓝 1) ∧
      Tendsto (fun x ↦ (∑' n, a n * x ^ n) / V (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c) := by
  -- the series converges for `0 < x < 1`, since its sum does not vanish near `1`
  have hsum (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : Summable fun n ↦ a n * x ^ n := by
    obtain ⟨z, hz, hxz⟩ := ((h.eventually_ne hc).and (Ioo_mem_nhdsLT hx.2)).exists
    have hz' : Summable fun n ↦ a n * z ^ n := by
      by_contra hns
      exact hz (by rw [tsum_eq_zero_of_not_summable hns, zero_div])
    refine summable_powerSeries_of_norm_lt hz'.hasSum.tendsto_sum_nat.cauchySeq ?_
    rw [norm_of_nonneg hx.1.le, norm_of_nonneg (hx.1.trans hxz.1).le]
    exact hxz.1
  have hm : Measurable fun t : Ici (2 : ℝ) ↦ (∑' n, a n * (1 - (t : ℝ)⁻¹) ^ n) / c := by
    refine Measurable.div_const (measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (t : Ici (2 : ℝ)) ↦ ∑ k ∈ Finset.range n, a k * (1 - (t : ℝ)⁻¹) ^ k)
      (fun n ↦ by fun_prop) (tendsto_pi_nhds.2 fun t ↦ ?_)) c
    have ht : 1 < (t : ℝ) := one_lt_two.trans_le (mem_Ici.1 t.property)
    exact (hsum _ ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ ht),
      sub_lt_self _ (by positivity)⟩).hasSum.tendsto_sum_nat
  obtain ⟨V, hVm, hV⟩ :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ici).exists_measurable_extend hm fun _ ↦ ⟨0⟩
  have hVe {y : ℝ} (hy : 2 ≤ y) : V y = (∑' n, a n * (1 - y⁻¹) ^ n) / c := congrFun hV ⟨y, hy⟩
  have hVG : Tendsto (fun y ↦ V y / G y) atTop (𝓝 1) := by
    refine (div_self hc ▸ (h.comp tendsto_one_sub_inv).div_const c).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with y hy
    rw [hVe hy, Function.comp_apply, sub_sub_cancel, inv_inv, div_right_comm]
  refine ⟨V, hG.of_tendsto_div hVG one_pos, hVm, hVG, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h.eventually_ne hc, tendsto_inv_one_sub.eventually_ge_atTop 2] with x hx hx2
  rw [hVe hx2, inv_inv, sub_sub_cancel, div_div_cancel₀ (div_ne_zero_iff.1 hx).1]

/-- Changing finitely many coefficients does not affect the limit of the power series on a scale
`G → ∞`. -/
private theorem tendsto_tsum_div_of_eventuallyEq {b : ℕ → ℝ} (hab : a =ᶠ[atTop] b)
    (hG : Tendsto G atTop atTop)
    (h : Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun x ↦ (∑' n, b n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hab
  set P : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range N, (b k - a k) * x ^ k
  have hP : Continuous P := by fun_prop
  have hle (x : ℝ) : ‖∑' n, b n * x ^ n - ∑' n, a n * x ^ n‖ ≤ ‖P x‖ := by
    have hd : HasSum (fun n ↦ b n * x ^ n - a n * x ^ n) (P x) := by
      simp only [← sub_mul]
      exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [hN n (not_lt.1 (Finset.mem_range.not.1 hn)), sub_self, zero_mul]
    by_cases hs : Summable fun n ↦ a n * x ^ n
    · have hs' : Summable fun n ↦ b n * x ^ n := by
        simpa only [sub_add_cancel] using hd.summable.add hs
      rw [← hs'.tsum_sub hs, hd.tsum_eq]
    · have hs' : ¬ Summable fun n ↦ b n * x ^ n := fun h ↦ hs <| by
        simpa only [sub_sub_cancel] using h.sub hd.summable
      simp [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']
  have h0 : Tendsto (fun x ↦ (∑' n, b n * x ^ n - ∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1)
      (𝓝 0) := by
    have h1 := (((hP.tendsto 1).mono_left nhdsWithin_le_nhds).div_atTop
      (hG.comp tendsto_inv_one_sub)).norm
    rw [norm_zero] at h1
    refine squeeze_zero_norm (fun x ↦ ?_) h1
    rw [Function.comp_apply, norm_div, norm_div]
    exact div_le_div_of_nonneg_right (hle x) (norm_nonneg _)
  simpa only [← add_div, add_sub_cancel, add_zero] using h.add h0

/-- Changing finitely many terms does not affect the limit of the partial sums on a scale
`G → ∞`. -/
private theorem tendsto_sum_range_natFloor_div_of_eventuallyEq {b : ℕ → ℝ} (hab : a =ᶠ[atTop] b)
    (hG : Tendsto G atTop atTop)
    (h : Tendsto (fun y ↦ (∑ k ∈ Finset.range (⌊y⌋₊ + 1), a k) / G y) atTop (𝓝 c)) :
    Tendsto (fun y ↦ (∑ k ∈ Finset.range (⌊y⌋₊ + 1), b k) / G y) atTop (𝓝 c) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hab
  have h0 := h.add ((tendsto_const_nhds (x := ∑ k ∈ Finset.range N, (b k - a k))).div_atTop hG)
  rw [add_zero] at h0
  refine h0.congr' ?_
  filter_upwards [tendsto_nat_floor_atTop.eventually_ge_atTop N] with y hy
  rw [← add_div, ← Finset.eventually_constant_sum (fun n hn ↦ by rw [hN n hn, sub_self])
    (Nat.le_succ_of_le hy), Finset.sum_sub_distrib, add_sub_cancel]

/-- The Hardy–Littlewood–Karamata theorem, Tauberian half, for coefficients that have eventually one
sign, with the partial sums taken at real arguments. -/
private theorem IsRegularlyVarying.tendsto_sum_range_natFloor_div (hG : IsRegularlyVarying ρ G)
    (ha : (∀ᶠ n in atTop, 0 ≤ a n) ∨ ∀ᶠ n in atTop, a n ≤ 0)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n)
    (h : Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun y ↦ (∑ k ∈ Finset.range (⌊y⌋₊ + 1), a k) / G y) atTop
      (𝓝 (c / Gamma (1 + ρ))) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_div]
    refine ((isBigO_sum_range_natFloor_tsum ha hsum).mul
      (Asymptotics.isBigO_refl (fun y ↦ (G y)⁻¹) atTop)).trans_tendsto ?_
    simpa only [Function.comp_def, sub_sub_cancel, inv_inv, div_eq_mul_inv] using
      h.comp tendsto_one_sub_inv
  -- Induction on a natural number `m` with `0 < ρ + m`.
  obtain ⟨m, hm⟩ := exists_nat_gt (-ρ)
  replace hm : 0 < ρ + m := by linarith
  induction m generalizing ρ a G with
  | zero =>
    replace hm : 0 < ρ := by simpa using hm
    wlog hpos : ∀ᶠ n in atTop, 0 ≤ a n generalizing a c
    · have := this (a := fun n ↦ -a n) (neg_ne_zero.2 hc) (ha.symm.imp (·.mono fun n ↦ neg_nonneg.2)
        (·.mono fun n ↦ neg_nonpos.2)) (fun x hx ↦ by simpa only [neg_mul] using (hsum x hx).neg)
        (by simpa only [neg_mul, tsum_neg, neg_div] using h.neg)
        ((ha.resolve_left hpos).mono fun n ↦ neg_nonneg.2)
      simpa only [Finset.sum_neg_distrib, neg_div, neg_neg] using this.neg
    obtain ⟨V, hV, hVm, hVG, hlim⟩ := hG.exists_measurable_tendsto_div hc h
    have hVtop := hV.tendsto_atTop hVm hm
    have hVm' : ∃ b : ℝ, Measurable fun t : Ici b ↦ V t := ⟨0, hVm.comp measurable_subtypeVal⟩
    have habs : a =ᶠ[atTop] fun n ↦ |a n| := hpos.mono fun n hn ↦ (abs_of_nonneg hn).symm
    -- Apply the theorem for nonnegative coefficients to `|a n|`.
    have h1 := (hV.tendsto_comp_natFloor_div_iff hVm').2 <|
      (hV.tendsto_tsum_mul_pow_div_iff hVm' (by linarith) (fun n ↦ abs_nonneg (a n))
        (fun x hx ↦ by simpa only [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _)] using
          (hsum x hx).abs) c).1 (tendsto_tsum_div_of_eventuallyEq habs hVtop hlim)
    have h2 := (tendsto_sum_range_natFloor_div_of_eventuallyEq habs.symm hVtop h1).mul hVG
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [hV.eventually_pos] with y hy using div_mul_div_cancel₀ hy.ne'
  | succ m ih =>
    -- The partial sums have the power series `(∑ a n x ^ n) / (1 - x)`; apply the case `ρ + 1`.
    have hS (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) := hasSum_sum_range_mul_pow (a := a)
      (by rw [norm_of_nonneg hx.1.le]; exact hx.2) (hsum x hx)
    have hG' : IsRegularlyVarying (1 + ρ) fun y ↦ y * G y := by
      simpa only [rpow_one] using (isRegularlyVarying_rpow 1).mul hG
    have hmono := exists_monotoneOn_or_antitoneOn_sum_range ha
    have hsign := hmono.choose_spec.elim (·.eventually_ge_or_eventually_le 0)
      (·.eventually_ge_or_eventually_le 0)
    have h1 := ih hG' hsign (fun x hx ↦ (hS x hx).summable) (h.congr' <| by
      filter_upwards [Ioo_mem_nhdsLT one_pos] with x hx
      rw [(hS x hx).tsum_eq, mul_comm (1 - x)⁻¹,
        mul_div_mul_right _ _ (inv_ne_zero (sub_pos.2 hx.2).ne')]) (by push_cast at hm; linarith)
    have h2 := hG'.tendsto_mul_natFloor_div hmono h1
    rw [mul_div_Gamma_one_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with y hy using mul_div_mul_left _ _ hy

/-- **The Hardy–Littlewood–Karamata theorem, Tauberian half, for eventually nonnegative
coefficients.** Let `a n ≥ 0` for all large `n`, let `∑ a n x ^ n` converge for `0 < x < 1`, and
let `G` be regularly varying with any real index `ρ`; `G` need not be measurable. If
`∑ a n x ^ n / G (1 / (1 - x)) → c` as `x ↑ 1`, then
`(a 0 + ⋯ + a n) / G n → c / Γ(1 + ρ)`. -/
theorem IsRegularlyVarying.tendsto_sum_range_div_of_eventually_nonneg
    (hG : IsRegularlyVarying ρ G) (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n)
    (h : Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) / G n) atTop
      (𝓝 (c / Gamma (1 + ρ))) := by
  simpa [Function.comp_def] using
    (hG.tendsto_sum_range_natFloor_div (.inl ha) hsum h).comp tendsto_natCast_atTop_atTop

/-- **The Tauberian theorem for eventually monotone coefficients.** Let `a` be nondecreasing or
nonincreasing from some index on, let `∑ a n x ^ n` converge for `0 < x < 1`, and let `G` be
regularly varying with any real index `ρ`; `G` need not be measurable. If
`∑ a n x ^ n / G (1 / (1 - x)) → c` as `x ↑ 1`, then `n a n / G n → c / Γ(ρ)`. -/
theorem IsRegularlyVarying.tendsto_natCast_mul_div_of_eventually_monotone
    (hG : IsRegularlyVarying ρ G) (ha : ∃ N, MonotoneOn a (Ici N) ∨ AntitoneOn a (Ici N))
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n)
    (h : Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ n * a n / G n) atTop (𝓝 (c / Gamma ρ)) := by
  have hsign := ha.choose_spec.elim (·.eventually_ge_or_eventually_le 0)
    (·.eventually_ge_or_eventually_le 0)
  rw [← mul_div_Gamma_one_add]
  simpa [Function.comp_def] using (hG.tendsto_mul_natFloor_div ha
    (hG.tendsto_sum_range_natFloor_div hsign hsum h)).comp tendsto_natCast_atTop_atTop

/-- **The Tauberian theorem for eventually monotone coefficients**, with the normalisation
`x ^ ρ L x`: let `a` be nondecreasing or nonincreasing from some index on, let `∑ a n x ^ n`
converge for `0 < x < 1`, and let `L` be slowly varying, not necessarily measurable. If
`∑ a n x ^ n / ((1 - x) ^ (-ρ) L (1 / (1 - x))) → c` as `x ↑ 1`, then
`a n / (n ^ (ρ - 1) L n) → c / Γ(ρ)`, for every real `ρ`. -/
theorem tendsto_div_of_eventually_monotone {L : ℝ → ℝ} (hL : IsRegularlyVarying 0 L)
    (ha : ∃ N, MonotoneOn a (Ici N) ∨ AntitoneOn a (Ici N))
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n)
    (h : Tendsto (fun x ↦ (∑' n, a n * x ^ n) / ((1 - x) ^ (-ρ) * L (1 - x)⁻¹)) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ a n / ((n : ℝ) ^ (ρ - 1) * L n)) atTop (𝓝 (c / Gamma ρ)) := by
  have hG : IsRegularlyVarying ρ fun x ↦ x ^ ρ * L x := by
    simpa using (isRegularlyVarying_rpow ρ).mul hL
  refine (hG.tendsto_natCast_mul_div_of_eventually_monotone ha hsum
    (by simpa only [rpow_neg_eq_inv_rpow] using h)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← mul_div_mul_left (a n) _ hn', rpow_sub_one hn', ← mul_assoc, mul_div_cancel₀ _ hn']

end TauCeti
