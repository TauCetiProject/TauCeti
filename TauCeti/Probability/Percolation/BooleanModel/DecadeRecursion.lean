/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecificLimits.ContractionRecursion
import TauCeti.Data.Nat.Log

/-!
# The decade recursion for subcritical Boolean percolation

A renormalisation inequality for crossing or percolation probabilities in the Poisson Boolean model
relates a rescaled probability `f α` at scale `α ≥ 10` to its square at scale `α / 10` plus a tail
contribution `g α`:

`f α ≤ f (α / 10) ^ 2 + g α`.

When `f` is nonnegative on `[1, ∞)`, satisfies `f ≤ 1 / 2` on the initial decade `[1, 10)`, and
`g ≤ 1 / 4` on `[10, ∞)`, `TauCeti.scale_le_half` (at `s = 10`) keeps `f ≤ 1 / 2` everywhere on
`[1, ∞)`. The quadratic term then drops below a linear halving step `f (α / 10) / 2`
(`TauCeti.scale_le_half_add`), so `g α → 0` forces `f α → 0`, and for every base scale `β > 0` and
weight `ρ : ℝ`, summability of `ρ ^ n * g (10 ^ n * β)` implies summability of
`ρ ^ n * f (10 ^ n * β)`.

This file specializes the general scale recursion of
`TauCeti.Analysis.SpecificLimits.ContractionRecursion` to `s = 10` (`TauCeti.decade_recursion`) and
records sharpness and negative controls for the hypotheses.

## Main results

* `TauCeti.decade_recursion`: specialization of `TauCeti.tendsto_zero_of_scale_recursion` and
  `TauCeti.summable_of_scale_recursion` to `s = 10`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220, Lemma 3.7.
* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017), Lemma 13.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **The decade recursion.** Let `f ≥ 0` on `[1, ∞)` with `f ≤ 1 / 2` on `[1, 10)`, and let
`g α ≤ 1 / 4` and `f α ≤ f (α / 10) ^ 2 + g α` for `α ≥ 10`. Then `g α → 0` implies `f α → 0`,
and for every `β > 0` and real weight `ρ`, summability of `ρ ^ n * g (10 ^ n * β)` implies
summability of `ρ ^ n * f (10 ^ n * β)`. -/
theorem decade_recursion {f g : ℝ → ℝ} (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α)
    (hf1 : ∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) (hg : ∀ α, 10 ≤ α → g α ≤ 1 / 4)
    (hrec : ∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) :
    (Tendsto g atTop (𝓝 0) → Tendsto f atTop (𝓝 0)) ∧
      ∀ {β : ℝ}, 0 < β → ∀ ρ : ℝ,
        Summable (fun n : ℕ ↦ ρ ^ n * g (10 ^ n * β)) →
          Summable (fun n : ℕ ↦ ρ ^ n * f (10 ^ n * β)) :=
  ⟨tendsto_zero_of_scale_recursion (by norm_num) hf0 hf1 hg hrec,
    fun hβ ρ ↦ summable_of_scale_recursion (by norm_num) hf0 hf1 hg hrec hβ ρ⟩

/-! ### Sharpness and negative controls -/

/-- Negative control for `f ≤ 1 / 2`: taking `f = 2` on `[1, 10]` and `g = 0` yields the exact
recursion solution `f (10 ^ n) = 2 ^ (2 ^ (n - 1))` for `n ≥ 1`, with `f (10 ^ 4) = 256` and
`¬ Tendsto f atTop (𝓝 0)`. -/
example : ∃ f : ℝ → ℝ, (∀ α, 1 ≤ α → 0 ≤ f α) ∧ (∀ α ∈ Icc (1 : ℝ) 10, f α = 2) ∧
    (∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + 0) ∧
    (∀ n : ℕ, 1 ≤ n → f (10 ^ n) = 2 ^ (2 ^ (n - 1))) ∧ f (10 ^ 4) = 256 ∧
    ¬ Tendsto f atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun α ↦ (2 : ℝ) ^ (2 ^ (Nat.clog 10 ⌈α⌉₊ - 1))
  have hf_val : ∀ n : ℕ, 1 ≤ n → f (10 ^ n) = 2 ^ (2 ^ (n - 1)) := fun n _ ↦ by
    have hceil : ⌈(10 : ℝ) ^ n⌉₊ = 10 ^ n := by exact_mod_cast Nat.ceil_natCast (10 ^ n)
    simp only [f, hceil, Nat.clog_pow 10 n (by norm_num)]
  refine ⟨f, fun _ _ ↦ by positivity, fun α hα ↦ ?_, fun α hα ↦ ?_, hf_val, ?_, ?_⟩
  · have hclog : Nat.clog 10 ⌈α⌉₊ ≤ 1 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num), pow_one, Nat.ceil_le]
      exact_mod_cast hα.right
    simp [f, show Nat.clog 10 ⌈α⌉₊ - 1 = 0 by omega]
  · rcases eq_or_lt_of_le hα with rfl | hlt
    · have h1 : Nat.clog 10 ⌈(10 : ℝ)⌉₊ = 1 := by
        have hceil : ⌈(10 : ℝ)⌉₊ = 10 := by exact_mod_cast Nat.ceil_natCast 10
        rw [hceil]; simpa only [pow_one] using Nat.clog_pow 10 1 (by norm_num)
      simp only [f, h1, div_self (by norm_num : (10 : ℝ) ≠ 0)]; norm_num
    · have h0 : 0 < Nat.clog 10 ⌈α / 10⌉₊ :=
        Nat.clog_pos (by norm_num) (Nat.lt_ceil.2 (by norm_num; linarith))
      have hcl : Nat.clog 10 ⌈α / 10⌉₊ = Nat.clog 10 ⌈α⌉₊ - 1 := by
        simpa only [Nat.cast_ofNat] using Nat.clog_ceil_div_base 10 α
      have hexp : Nat.clog 10 ⌈α⌉₊ - 1 = (Nat.clog 10 ⌈α / 10⌉₊ - 1) + 1 := by omega
      simp only [f, hexp, pow_succ, mul_two, pow_add, add_zero]
      linarith
  · rw [hf_val 4 (by norm_num)]; norm_num
  · intro ht
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 ht) 1 zero_lt_one
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max T 10) (by norm_num : (1 : ℝ) < 10)
    have hn1 : 1 ≤ n := by
      by_contra h0; push Not at h0
      have : n = 0 := by omega
      subst this; linarith [le_max_right T (10 : ℝ)]
    have hdist := hT (10 ^ n) ((le_max_left T 10).trans hn.le)
    rw [Real.dist_eq, sub_zero, hf_val n hn1, abs_of_nonneg (by positivity)] at hdist
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (n - 1)) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) Nat.one_le_two_pow
    linarith

/-- Negative control for `g → 0`: with `f = 1 / 2` and `g = 1 / 4`, all hypotheses of
`decade_recursion` hold, yet `f` does not tend to `0` and `∑ f (10 ^ n)` diverges. -/
example : ∃ f g : ℝ → ℝ, (∀ α, 1 ≤ α → 0 ≤ f α) ∧ (∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) ∧
    (∀ α, 10 ≤ α → g α ≤ 1 / 4) ∧ (∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) ∧
    ¬ Tendsto f atTop (𝓝 0) ∧ ¬ Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 1)) := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 4, fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · intro ht
    have h := tendsto_nhds_unique ht tendsto_const_nhds
    norm_num at h
  · intro hs
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) ^ n * (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := by simp
    have h := tendsto_nhds_unique hs.tendsto_atTop_zero h1
    norm_num at h

/-- Sharpness of `g ≤ 1 / 4`: dropping the upper bound on `g` breaks `TauCeti.scale_le_half`,
`TauCeti.decade_recursion`, and summability even when `g` vanishes beyond `100` (so `g → 0` and
`∑ g (10 ^ n)` converges). -/
example : ∃ f g : ℝ → ℝ, (∀ α, 1 ≤ α → 0 ≤ f α) ∧ (∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) ∧
    (∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) ∧ Tendsto g atTop (𝓝 0) ∧
    Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * g (10 ^ n * 1)) ∧
    ¬ (∀ α, 1 ≤ α → f α ≤ 1 / 2) ∧ ¬ Tendsto f atTop (𝓝 0) ∧
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 1)) := by
  let f : ℝ → ℝ := fun α ↦ if α ≤ 10 then 0 else 1
  let g : ℝ → ℝ := fun α ↦ if α ≤ 100 then 1 else 0
  refine ⟨f, g, fun α _ ↦ by dsimp [f]; split_ifs <;> norm_num,
    fun α hα ↦ by dsimp [f]; simp [hα.right.le], fun α _ ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [f, g]
    by_cases h1 : α ≤ 10
    · simp only [h1, ↓reduceIte, show α ≤ 100 by linarith]; positivity
    · by_cases h2 : α ≤ 100
      · simp only [h1, h2, ↓reduceIte]
        nlinarith [sq_nonneg (if α / 10 ≤ 10 then (0 : ℝ) else 1)]
      · simp only [h1, h2, show ¬ α / 10 ≤ 10 by linarith, ↓reduceIte]; norm_num
  · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨101, fun α hα ↦ ?_⟩)
    simp [g, show ¬ α ≤ 100 by linarith]
  · refine summable_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ ?_
    have hn3 : 3 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    have h100 : (100 : ℝ) < (10 : ℝ) ^ n :=
      lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hn3)
    simp [g, show ¬ (10 : ℝ) ^ n ≤ 100 by linarith]
  · intro hle
    have := hle 20 (by norm_num)
    simp [f] at this; norm_num at this
  · intro ht
    have hev : f =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
      eventually_atTop.2 ⟨11, fun α hα ↦ by simp [f, show ¬ α ≤ 10 by linarith]⟩
    have h := tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
    norm_num at h
  · intro hs
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 1)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
      have h10 : (10 : ℝ) < (10 : ℝ) ^ n :=
        lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hn)
      simp [f, show ¬ (10 : ℝ) ^ n ≤ 10 by linarith]
    have h := tendsto_nhds_unique hs.tendsto_atTop_zero h1
    norm_num at h

/-- Sharpness of `0 < β` in `decade_recursion`: at `β = 0`, the orbit stays outside `[1, ∞)`, so
summability of `g (10 ^ n * 0)` does not imply summability of `f (10 ^ n * 0)`. -/
example : ∃ f g : ℝ → ℝ, (∀ α, 1 ≤ α → 0 ≤ f α) ∧ (∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) ∧
    (∀ α, 10 ≤ α → g α ≤ 1 / 4) ∧ (∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) ∧
    Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * g (10 ^ n * 0)) ∧
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 0)) := by
  let f : ℝ → ℝ := fun α ↦ if 1 ≤ α then 0 else 1
  refine ⟨f, fun _ ↦ 0, fun α hα ↦ by simp [f, hα], fun α hα ↦ by simp [f, hα.left],
    fun _ _ ↦ by norm_num, fun α hα ↦ by
      simp only [f, show (1 : ℝ) ≤ α by linarith, ↓reduceIte, add_zero]
      split_ifs <;> norm_num,
    by simp, ?_⟩
  intro hs
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 0)) atTop (𝓝 1) := by
    have h0 : f 0 = 1 := by simp [f]
    simp [h0]
  have h := tendsto_nhds_unique hs.tendsto_atTop_zero h1
  norm_num at h

end TauCeti
