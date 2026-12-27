/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Regularly varying sequences

A real sequence `a` is regularly varying with index `ρ` when its extension `x ↦ a ⌈x⌉₊` to the real
line is. When `a n > 0` for large `n`, this means for the ratios of the sequence itself that
`a (m i) / a (n i) → r ^ ρ` whenever `n i → ∞` and `m i / n i → r`, for every `r > 0`. Examples are
the norming constants `a n`, positive for large `n`, with which normalized sums of independent
identically distributed real random variables converge in distribution to a stable law with index
`α`: they are regularly varying with index `ρ = 1 / α`.

## Main results

* `TauCeti.isRegularlyVarying_natCeil_of_tendsto_div`: an eventually positive sequence whose ratios
  converge in this way is regularly varying.
* `TauCeti.IsRegularlyVarying.tendsto_div_of_natCeil`: the ratios of a regularly varying sequence
  converge in this way, along any filter. The ratio `r = 0` is allowed when the index is positive.
* `TauCeti.IsRegularlyVarying.potter_bound_of_natCeil`: Potter's bounds,
  `a m / a n ≤ C max ((m / n) ^ (ρ + ε)) ((m / n) ^ (ρ - ε))` for all large `m` and `n`, when
  `ε > 0` and `C > 1`.
* `TauCeti.IsRegularlyVarying.eventually_forall_le_mul_rpow_mul_of_natCeil`: their case `m ≥ n`,
  `a m ≤ C (m / n) ^ σ a n` for all large `n`, when `σ > ρ` and `C > 1`.
* `TauCeti.IsRegularlyVarying.exists_forall_abs_div_le_of_natCeil`: Potter's bounds for
  `|a m / a n|` and all `m, n ≥ 1`, when `ε > 0`, with some constant `C > 0`.
* `TauCeti.IsRegularlyVarying.eventually_rpow_le_and_le_rpow_of_natCeil`: `a n` lies between
  `n ^ (ρ - ε)` and `n ^ (ρ + ε)` for all large `n`, when `ε > 0`.
* `TauCeti.IsRegularlyVarying.isLittleO_rpow_of_natCeil`: `a n = o(n ^ σ)` for every `σ > ρ`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §1.9, and
  Theorem 1.5.6 (ii) and (iii) for Potter's bounds.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

variable {ρ : ℝ} {a : ℕ → ℝ}

/-- An eventually positive sequence `a` is regularly varying with index `ρ` if
`a (m j) / a (n j) → x ^ ρ` for every `x > 0` and all sequences of natural numbers with
`n j → ∞` and `m j / n j → x`. -/
theorem isRegularlyVarying_natCeil_of_tendsto_div (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : ∀ x > 0, ∀ m n : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun j ↦ (m j : ℝ) / n j) atTop (𝓝 x) →
        Tendsto (fun j ↦ a (m j) / a (n j)) atTop (𝓝 (x ^ ρ))) :
    IsRegularlyVarying ρ (fun x ↦ a ⌈x⌉₊) where
  eventually_pos := tendsto_nat_ceil_atTop.eventually ha
  tendsto_div x hx := by
    have hratio : Tendsto (fun t : ℝ ↦ (⌈t * x⌉₊ : ℝ) / ⌈t⌉₊) atTop (𝓝 x) := by
      have := (tendsto_nat_ceil_mul_div_atTop hx.le).div (tendsto_nat_ceil_div_atTop (R := ℝ))
        one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Pi.div_apply, div_div_div_cancel_right₀ ht.ne', mul_comm]
    exact tendsto_of_seq_tendsto fun s hs ↦
      h x hx _ _ (tendsto_nat_ceil_atTop.comp hs) (hratio.comp hs)

/-- The case `r > 0` of `TauCeti.IsRegularlyVarying.tendsto_div_of_natCeil`, by the uniform
convergence theorem. -/
private theorem IsRegularlyVarying.tendsto_div_of_natCeil_of_pos
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {r : ℝ} (hr : 0 < r) {ι : Type*} {l : Filter ι}
    {m n : ι → ℕ} (hn : Tendsto n l atTop) (hmn : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 r)) :
    Tendsto (fun i ↦ a (m i) / a (n i)) l (𝓝 (r ^ ρ)) := by
  have hunif := h.tendstoUniformlyOn (measurable_from_nat.comp Nat.measurable_ceil) (half_pos hr)
    (b := 2 * r)
  have hr' : Set.Icc (r / 2) (2 * r) ∈ 𝓝 r := Icc_mem_nhds (half_lt_self hr) (by linarith)
  refine ((hunif.comp_tendsto (tendsto_natCast_atTop_atTop.comp hn)).tendsto_comp
    (Real.continuousAt_rpow_const r ρ (Or.inl hr.ne')).continuousWithinAt
    (by rwa [nhdsWithin_eq_nhds.2 hr'])).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hni
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hni.ne' : (n i : ℝ) ≠ 0)]

/-- **Potter's bounds for a regularly varying sequence.** If `a` is regularly varying with index
`ρ`, then for `ε > 0` and `C > 1` there is `N ≥ 1` such that `a n > 0` for `n ≥ N` and
`a m / a n ≤ C max ((m / n) ^ (ρ + ε)) ((m / n) ^ (ρ - ε))` for all `m, n ≥ N`. -/
theorem IsRegularlyVarying.potter_bound_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    {ε C : ℝ} (hε : 0 < ε) (hC : 1 < C) :
    ∃ N : ℕ, 0 < N ∧ (∀ n ≥ N, 0 < a n) ∧ ∀ m n : ℕ, N ≤ m → N ≤ n →
      a m / a n ≤ C * max (((m : ℝ) / n) ^ (ρ + ε)) (((m : ℝ) / n) ^ (ρ - ε)) := by
  obtain ⟨x₀, hx₀, hpos, hU⟩ :=
    h.potter_bound (measurable_from_nat.comp Nat.measurable_ceil) hε hC
  refine ⟨⌈x₀⌉₊, Nat.ceil_pos.2 hx₀, fun n hn ↦ ?_, fun m n hm hn ↦ ?_⟩
  · simpa using hpos n (Nat.ceil_le.1 hn)
  · simpa using hU n m (Nat.ceil_le.1 hn) (Nat.ceil_le.1 hm)

/-- **Potter's bounds for all terms of a regularly varying sequence.** If `a` is regularly varying
with index `ρ`, then for every `ε > 0` some constant `C > 0` satisfies
`|a m / a n| ≤ C max ((m / n) ^ (ρ + ε)) ((m / n) ^ (ρ - ε))` for all `m, n ≥ 1`. Finitely many
terms of `a` may vanish or be negative; the ratio is `0` when `a n = 0`. -/
theorem IsRegularlyVarying.exists_forall_abs_div_le_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
      |a m / a n| ≤ C * max (((m : ℝ) / n) ^ (ρ + ε)) (((m : ℝ) / n) ^ (ρ - ε)) := by
  obtain ⟨C, hC0, hC⟩ := h.potter_bound_of_abs_log_le (measurable_from_nat.comp Nat.measurable_ceil)
    one_pos (fun M ↦ ⟨∑ k ∈ Finset.range (⌈M⌉₊ + 1), |Real.log (a k)|, fun x hx ↦
      Finset.single_le_sum (f := fun k ↦ |Real.log (a k)|) (fun k _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono hx.2)))⟩) hε
  refine ⟨C, hC0, fun m n hm hn ↦ ?_⟩
  simpa using hC n m (Nat.one_le_cast_iff_ne_zero.2 hn) (Nat.one_le_cast_iff_ne_zero.2 hm)

/-- The terms of a sequence that is regularly varying with index `ρ` eventually lie between the
powers of `n` with exponents `ρ - ε` and `ρ + ε`, for every `ε > 0`. -/
theorem IsRegularlyVarying.eventually_rpow_le_and_le_rpow_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (ρ - ε) ≤ a n ∧ a n ≤ (n : ℝ) ^ (ρ + ε) := by
  simpa using tendsto_natCast_atTop_atTop.eventually
    (h.eventually_rpow_le_and_le_rpow (measurable_from_nat.comp Nat.measurable_ceil) hε)

/-- A sequence that is regularly varying with index `ρ` is `o(n ^ σ)` for every `σ > ρ`. -/
theorem IsRegularlyVarying.isLittleO_rpow_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊)
    {σ : ℝ} (hσ : ρ < σ) : a =o[atTop] fun n ↦ (n : ℝ) ^ σ := by
  simpa [Function.comp_def] using
    (h.isLittleO_rpow (measurable_from_nat.comp Nat.measurable_ceil) hσ).comp_tendsto
      tendsto_natCast_atTop_atTop

/-- The case `r = 0` of `TauCeti.IsRegularlyVarying.tendsto_div_of_natCeil`, by Potter's bounds. -/
private theorem IsRegularlyVarying.tendsto_div_of_natCeil_of_zero
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ) {ι : Type*} {l : Filter ι}
    {m n : ι → ℕ} (hn : Tendsto n l atTop) (hmn : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 0)) :
    Tendsto (fun i ↦ a (m i) / a (n i)) l (𝓝 0) := by
  have ha : Tendsto a atTop atTop := by
    simpa [Function.comp_def] using (h.tendsto_atTop
      (measurable_from_nat.comp Nat.measurable_ceil) hρ).comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC0, hC⟩ := h.exists_forall_abs_div_le_of_natCeil (half_pos hρ)
  have hlim : Tendsto (fun i ↦ C * max (((m i : ℝ) / n i) ^ (ρ + ρ / 2))
      (((m i : ℝ) / n i) ^ (ρ - ρ / 2)) + |a 0 / a (n i)|) l (𝓝 0) := by
    simpa using (((hmn.rpow_const_nhds_zero (by linarith)).max
      (hmn.rpow_const_nhds_zero (by linarith))).const_mul C).add
        ((ha.comp hn).const_div_atTop (a 0)).abs
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hn.eventually_ne_atTop 0] with i hi
  rw [Real.norm_eq_abs]
  rcases eq_or_ne (m i) 0 with hm | hm
  · rw [hm]
    exact le_add_of_nonneg_left (by positivity)
  · exact le_add_of_le_of_nonneg (hC _ _ hm hi) (abs_nonneg _)

/-- **Ratios of a regularly varying sequence.** If `a` is regularly varying with index `ρ`, then
`a (m i) / a (n i) → r ^ ρ` along any filter on which `n i → ∞` and `m i / n i → r`, provided that
`r ≠ 0` or `ρ > 0`. -/
theorem IsRegularlyVarying.tendsto_div_of_natCeil (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {r : ℝ}
    (hr : r ≠ 0 ∨ 0 < ρ) {ι : Type*} {l : Filter ι} {m n : ι → ℕ} (hn : Tendsto n l atTop)
    (hmn : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 r)) :
    Tendsto (fun i ↦ a (m i) / a (n i)) l (𝓝 (r ^ ρ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rcases (ge_of_tendsto' hmn fun i ↦ by positivity).eq_or_lt with rfl | hr'
  · have hρ : 0 < ρ := hr.resolve_left (not_not.2 rfl)
    rw [Real.zero_rpow hρ.ne']
    exact h.tendsto_div_of_natCeil_of_zero hρ hn hmn
  · exact h.tendsto_div_of_natCeil_of_pos hr' hn hmn

/-- **Potter's bound for a regularly varying sequence.** If `a` is regularly varying with index `ρ`,
then for `σ > ρ` and `C > 1` the terms after a late index `n` grow at most like a power with
exponent `σ`: `a m ≤ C (m / n) ^ σ a n` for all large `n` and all `m ≥ n`. -/
theorem IsRegularlyVarying.eventually_forall_le_mul_rpow_mul_of_natCeil
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {σ C : ℝ} (hσ : ρ < σ) (hC : 1 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, a m ≤ C * ((m : ℝ) / n) ^ σ * a n := by
  obtain ⟨N, hN, hpos, hle⟩ := h.potter_bound_of_natCeil (sub_pos.2 hσ) hC
  filter_upwards [eventually_ge_atTop N] with n hn m hm
  have hmn : 1 ≤ (m : ℝ) / n := (one_le_div (Nat.cast_pos.2 (hN.trans_le hn))).2 (Nat.cast_le.2 hm)
  have := hle m n (hn.trans hm) hn
  rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le hmn (by linarith)), add_sub_cancel] at this
  exact (div_le_iff₀ (hpos n hn)).1 this

end TauCeti
