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
* `TauCeti.IsRegularlyVarying.eventually_forall_le_mul_rpow_mul_of_natCeil`: Potter's bound,
  `a m ≤ C (m / n) ^ σ a n` for `m ≥ n` and all large `n`, when `σ` exceeds the index and `C > 1`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §1.9, and
  Theorem 1.5.6(iii) for Potter's bound.
-/

public section

open Filter Topology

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

/-- The case `r = 0` of `TauCeti.IsRegularlyVarying.tendsto_div_of_natCeil`, by Potter's bounds. -/
private theorem IsRegularlyVarying.tendsto_div_of_natCeil_of_zero
    (h : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : 0 < ρ) {ι : Type*} {l : Filter ι}
    {m n : ι → ℕ} (hn : Tendsto n l atTop) (hmn : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 0)) :
    Tendsto (fun i ↦ a (m i) / a (n i)) l (𝓝 0) := by
  have hmeas : Measurable fun x : ℝ ↦ a ⌈x⌉₊ := measurable_from_nat.comp Nat.measurable_ceil
  have ha : Tendsto a atTop atTop := by
    simpa [Function.comp_def] using (h.tendsto_atTop hmeas hρ).comp tendsto_natCast_atTop_atTop
  -- Potter's bound for `m i ≥ x₀`, and a bound `B` of `|a k|` for the finitely many `k < x₀`.
  obtain ⟨x₀, -, hpos, hU⟩ := h.potter_bound hmeas (half_pos hρ) one_lt_two
  have hpos' {k : ℕ} (hk : ⌈x₀⌉₊ ≤ k) : 0 < a k := by simpa using hpos k (Nat.ceil_le.1 hk)
  set B : ℝ := ∑ k ∈ Finset.range ⌈x₀⌉₊, |a k|
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ abs_nonneg (a k)
  have hlim : Tendsto (fun i ↦ 2 * max (((m i : ℝ) / n i) ^ (ρ + ρ / 2))
      (((m i : ℝ) / n i) ^ (ρ - ρ / 2)) + B / a (n i)) l (𝓝 0) := by
    simpa using (((hmn.rpow_const_nhds_zero (by linarith)).max
      (hmn.rpow_const_nhds_zero (by linarith))).const_mul 2).add
        (tendsto_const_nhds.div_atTop (ha.comp hn))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hn.eventually_ge_atTop ⌈x₀⌉₊] with i hi
  have hni := hpos' hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hni]
  rcases lt_or_ge (m i) ⌈x₀⌉₊ with hm | hm
  · have : |a (m i)| ≤ B :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (a k)) (Finset.mem_range.2 hm)
    exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  · rw [abs_of_pos (hpos' hm)]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    simpa using hU (n i) (m i) (Nat.ceil_le.1 hi) (Nat.ceil_le.1 hm)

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
  obtain ⟨x₀, hx₀, hpos, hU⟩ := h.potter_bound (measurable_from_nat.comp Nat.measurable_ceil)
    (sub_pos.2 hσ) hC
  filter_upwards [eventually_ge_atTop ⌈x₀⌉₊] with n hn m hm
  have hn' : x₀ ≤ n := Nat.ceil_le.1 hn
  have hmn : (n : ℝ) ≤ m := Nat.cast_le.2 hm
  have han : 0 < a n := by simpa using hpos n hn'
  have hle := hU n m hn' (hn'.trans hmn)
  rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div (hx₀.trans_le hn')).2 hmn)
    (by linarith)), add_sub_cancel, Nat.ceil_natCast, Nat.ceil_natCast] at hle
  exact (div_le_iff₀ han).1 hle

end TauCeti
