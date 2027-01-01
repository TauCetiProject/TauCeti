/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecificLimits.GrowthComparison
import TauCeti.Topology.Algebra.Field

/-!
# The Poincaré–Perron theorem for second-order recurrences

Let `x` be a solution, for large `n`, of the recurrence

`x (n + 2) + f n * x (n + 1) + g n * x n = 0`

over a normed field, where `f n → -(ρ₁ + ρ₂)` and `g n → ρ₁ ρ₂`, so that `ρ₁`, `ρ₂` are the roots
of the limiting characteristic polynomial `t² - (ρ₁ + ρ₂) t + ρ₁ ρ₂`. If `‖ρ₁‖ ≠ ‖ρ₂‖` and `x` is
not eventually zero, then `x n ≠ 0` for large `n` and `x (n + 1) / x n` tends to `ρ₁` or to `ρ₂`.

## Main results

* `TauCeti.eventually_ne_zero_of_recurrence`: such a solution has no zeros for large `n`.
* `TauCeti.tendsto_succ_div_of_recurrence`: the limit of the ratios is `ρ₁` or `ρ₂`.
* `TauCeti.IsRecurrenceSolution.eventually_ne_zero`,
  `TauCeti.IsRecurrenceSolution.tendsto_succ_div`: the Poincaré–Perron theorem for
  `TauCeti.IsRecurrenceSolution`.

## References

* O. Perron, *Über einen Satz des Herrn Poincaré*, J. Reine Angew. Math. 136 (1909), 17–37.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  Appendix B, pp. 76–80.

The statement and the splitting of a solution into its two characteristic components are adapted
from `DLMFMathlib/Analysis/SpecificLimits/PoincarePerron.lean`
(`exists_ratio_limit_of_recurrence`) in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜] {x f g : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜}

/-- The components `x (n + 1) - ρ₂ x n` and `x (n + 1) - ρ₁ x n` are multiplied in one step by
`ρ₁` and `ρ₂`, up to an error which is small relative to the sum of their norms. -/
private theorem eventually_norm_component_bounds (hρ : ρ₁ ≠ ρ₂)
    (hf : Tendsto f atTop (𝓝 (-(ρ₁ + ρ₂)))) (hg : Tendsto g atTop (𝓝 (ρ₁ * ρ₂)))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ‖x (n + 1 + 1) - ρ₂ * x (n + 1)‖ ≤ ‖ρ₁‖ * ‖x (n + 1) - ρ₂ * x n‖ +
        δ * (‖x (n + 1) - ρ₂ * x n‖ + ‖x (n + 1) - ρ₁ * x n‖) ∧
      ‖ρ₂‖ * ‖x (n + 1) - ρ₁ * x n‖ -
        δ * (‖x (n + 1) - ρ₂ * x n‖ + ‖x (n + 1) - ρ₁ * x n‖) ≤
          ‖x (n + 1 + 1) - ρ₁ * x (n + 1)‖ := by
  have hD : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.2 hρ.symm
  -- The error is `p (x (n + 1) - ρ₂ x n) - q (x (n + 1) - ρ₁ x n)` with `p → 0` and `q → 0`.
  have hlim (ρ : 𝕜) : Tendsto
      (fun n => ((f n + (ρ₁ + ρ₂)) * ρ + (g n - ρ₁ * ρ₂)) / (ρ₂ - ρ₁)) atTop (𝓝 0) := by
    have := (((hf.add_const (ρ₁ + ρ₂)).mul_const ρ).add (hg.sub_const (ρ₁ * ρ₂))).div_const
      (ρ₂ - ρ₁)
    simpa using this
  filter_upwards [hx, (hlim ρ₁).norm.eventually_le_const (by simpa using hδ),
    (hlim ρ₂).norm.eventually_le_const (by simpa using hδ)] with n hn hp hq
  set p := ((f n + (ρ₁ + ρ₂)) * ρ₁ + (g n - ρ₁ * ρ₂)) / (ρ₂ - ρ₁) with hpdef
  set q := ((f n + (ρ₁ + ρ₂)) * ρ₂ + (g n - ρ₁ * ρ₂)) / (ρ₂ - ρ₁) with hqdef
  set y := x (n + 1) - ρ₂ * x n with hy
  set z := x (n + 1) - ρ₁ * x n with hz
  have he : p * y - q * z = -(f n + (ρ₁ + ρ₂)) * x (n + 1) - (g n - ρ₁ * ρ₂) * x n := by
    rw [hpdef, hqdef, hy, hz]
    field_simp
    ring
  have hle : ‖p * y - q * z‖ ≤ δ * (‖y‖ + ‖z‖) := by
    calc ‖p * y - q * z‖ ≤ ‖p‖ * ‖y‖ + ‖q‖ * ‖z‖ := by
          simpa only [norm_mul] using norm_sub_le (p * y) (q * z)
      _ ≤ δ * ‖y‖ + δ * ‖z‖ := by gcongr
      _ = δ * (‖y‖ + ‖z‖) := by ring
  have h₁ : x (n + 1 + 1) - ρ₂ * x (n + 1) = ρ₁ * y + (p * y - q * z) := by
    rw [he, hy]; linear_combination hn
  have h₂ : x (n + 1 + 1) - ρ₁ * x (n + 1) = ρ₂ * z + (p * y - q * z) := by
    rw [he, hz]; linear_combination hn
  rw [h₁, h₂, ← norm_mul, ← norm_mul]
  exact ⟨(norm_add_le _ _).trans (by gcongr),
    (sub_le_sub_left hle _).trans (norm_sub_le_norm_add _ _)⟩

/-- The two theorems below for `‖ρ₁‖ < ‖ρ₂‖`. -/
private theorem eventually_ne_zero_and_tendsto_succ_div (hρ : ‖ρ₁‖ < ‖ρ₂‖)
    (hf : Tendsto f atTop (𝓝 (-(ρ₁ + ρ₂)))) (hg : Tendsto g atTop (𝓝 (ρ₁ * ρ₂)))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    (∀ᶠ n in atTop, x n ≠ 0) ∧ (Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 ρ₁) ∨
      Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 ρ₂)) := by
  have hρ' : ρ₁ ≠ ρ₂ := fun h => hρ.ne (congrArg norm h)
  have hpos : ∀ᶠ n in atTop, 0 < ‖x (n + 1) - ρ₂ * x n‖ + ‖x (n + 1) - ρ₁ * x n‖ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx
    filter_upwards [eventually_ge_atTop N] with m hm
    by_contra! h
    have h₂ : x (m + 1) - ρ₂ * x m = 0 :=
      norm_le_zero_iff.1 ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
    have h₁ : x (m + 1) - ρ₁ * x m = 0 :=
      norm_le_zero_iff.1 ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
    -- Two consecutive zeros make the solution vanish from there on.
    have h0 : x m = 0 := (mul_eq_zero.1 (by linear_combination h₁ - h₂ :
      (ρ₂ - ρ₁) * x m = 0)).resolve_left (sub_ne_zero.2 hρ'.symm)
    have hall (n : ℕ) (hn : m ≤ n) : x n = 0 ∧ x (n + 1) = 0 := by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨h0, by simpa [h0] using h₁⟩
      | succ k hk ih => exact ⟨ih.2, by simpa [ih.1, ih.2] using hN k (hm.trans hk)⟩
    obtain ⟨n, hn, hxn⟩ := frequently_atTop.1 hne m
    exact hxn (hall n hn).1
  rcases tendsto_div_zero_or_tendsto_div_zero_of_growth_bounds
    (u := fun n => ‖x (n + 1) - ρ₂ * x n‖)
    (v := fun n => ‖x (n + 1) - ρ₁ * x n‖) hρ
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _) hpos
    (fun δ hδ => eventually_norm_component_bounds hρ' hf hg hx hδ) with ⟨hz, h⟩ | ⟨hz, h⟩
  · have := eventually_ne_zero_and_tendsto_div_of_tendsto_sub_mul_div_sub_mul_zero
      (hz.mono fun _ => norm_pos_iff.1)
      (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [norm_div] using h))
    exact ⟨this.1, .inr this.2⟩
  · have := eventually_ne_zero_and_tendsto_div_of_tendsto_sub_mul_div_sub_mul_zero
      (hz.mono fun _ => norm_pos_iff.1)
      (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [norm_div] using h))
    exact ⟨this.1, .inl this.2⟩

/-- A solution, for large `n`, of `x (n + 2) + f n * x (n + 1) + g n * x n = 0` with
`f n → -(ρ₁ + ρ₂)`, `g n → ρ₁ ρ₂` and `‖ρ₁‖ ≠ ‖ρ₂‖` that has nonzero terms of arbitrarily large
index has only nonzero terms from some index on. -/
theorem eventually_ne_zero_of_recurrence (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖)
    (hf : Tendsto f atTop (𝓝 (-(ρ₁ + ρ₂)))) (hg : Tendsto g atTop (𝓝 (ρ₁ * ρ₂)))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) : ∀ᶠ n in atTop, x n ≠ 0 := by
  rcases hρ.lt_or_gt with h | h
  · exact (eventually_ne_zero_and_tendsto_succ_div h hf hg hx hne).1
  · rw [add_comm] at hf
    rw [mul_comm] at hg
    exact (eventually_ne_zero_and_tendsto_succ_div h hf hg hx hne).1

/-- **The Poincaré–Perron theorem** for second-order recurrences. Let `x` satisfy, for large `n`,
`x (n + 2) + f n * x (n + 1) + g n * x n = 0` with `f n → -(ρ₁ + ρ₂)`, `g n → ρ₁ ρ₂` and
`‖ρ₁‖ ≠ ‖ρ₂‖`. If `x` is not eventually zero, then `x (n + 1) / x n` tends to `ρ₁` or to `ρ₂`. -/
theorem tendsto_succ_div_of_recurrence (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖)
    (hf : Tendsto f atTop (𝓝 (-(ρ₁ + ρ₂)))) (hg : Tendsto g atTop (𝓝 (ρ₁ * ρ₂)))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 ρ₁) ∨
      Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 ρ₂) := by
  rcases hρ.lt_or_gt with h | h
  · exact (eventually_ne_zero_and_tendsto_succ_div h hf hg hx hne).2
  · rw [add_comm] at hf
    rw [mul_comm] at hg
    exact (eventually_ne_zero_and_tendsto_succ_div h hf hg hx hne).2.symm

variable {a b : ℕ → 𝕜}

/-- **No zeros of large index.** Let `aₙ ≠ 0` for `n ≥ 1`, `bₙ → ρ₁ + ρ₂` and `aₙ → -ρ₁ ρ₂` with
`‖ρ₁‖ ≠ ‖ρ₂‖`. Then a solution `f ≠ 0` of `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` is eventually
nonzero. -/
theorem IsRecurrenceSolution.eventually_ne_zero (hf : IsRecurrenceSolution a b f)
    (ha0 : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n ≠ 0) (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ * ρ₂)))) (hf0 : f ≠ 0) : ∀ᶠ n in atTop, f n ≠ 0 :=
  eventually_ne_zero_of_recurrence hρ (hb.comp (tendsto_add_atTop_nat 1)).neg
    (by simpa using (ha.comp (tendsto_add_atTop_nat 1)).neg) (.of_forall hf.add_two_eq_zero)
    (hf.frequently_ne_zero ha0 hf0)

/-- **The Poincaré–Perron theorem** for `y(n + 1) = bₙ y(n) + aₙ y(n - 1)`. Let `aₙ ≠ 0` for
`n ≥ 1`, `bₙ → ρ₁ + ρ₂` and `aₙ → -ρ₁ ρ₂` with `‖ρ₁‖ ≠ ‖ρ₂‖`. Then `f(n + 1)/f(n)` tends to `ρ₁` or
to `ρ₂` for every solution `f ≠ 0`. -/
theorem IsRecurrenceSolution.tendsto_succ_div (hf : IsRecurrenceSolution a b f)
    (ha0 : ∀ ⦃n : ℕ⦄, 1 ≤ n → a n ≠ 0) (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ * ρ₂)))) (hf0 : f ≠ 0) :
    Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₁) ∨
      Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₂) :=
  tendsto_succ_div_of_recurrence hρ (hb.comp (tendsto_add_atTop_nat 1)).neg
    (by simpa using (ha.comp (tendsto_add_atTop_nat 1)).neg) (.of_forall hf.add_two_eq_zero)
    (hf.frequently_ne_zero ha0 hf0)

variable {u : ℕ → 𝕜}

/-- If the ratios of a solution `u` tend to the root `ρ₂` of larger modulus, then `f(n)/u(n)` is a
Cauchy sequence for every solution `f`: its increments decrease geometrically. -/
theorem IsRecurrenceSolution.cauchySeq_div
    (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u)
    (hρ : ‖ρ₁‖ < ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (hr : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 ρ₂)) :
    CauchySeq fun n => f n / u n := by
  have hρ₂ : ρ₂ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hρ)
  have hu0 : ∀ᶠ n in atTop, u n ≠ 0 :=
    (hr.eventually_ne hρ₂).mono fun n hn h => hn (by rw [h, div_zero])
  have hr' := hr.comp (tendsto_add_atTop_nat 1)
  -- the quotient of successive increments
  have hq : Tendsto (fun n => (b (n + 1) - u (n + 2) / u (n + 1)) / (u (n + 2) / u (n + 1)))
      atTop (𝓝 (ρ₁ / ρ₂)) := by
    simpa [Pi.div_def, Function.comp_def] using
      ((hb.comp (tendsto_add_atTop_nat 1)).sub hr').div hr' hρ₂
  obtain ⟨θ, hθ, hθ1⟩ := exists_between (norm_div ρ₁ ρ₂ ▸ (div_lt_one (norm_pos_iff.2 hρ₂)).2 hρ)
  refine cauchySeq_of_summable_dist (summable_of_ratio_norm_eventually_le hθ1 ?_)
  filter_upwards [hq.norm.eventually_le_const hθ, hu0, (tendsto_add_atTop_nat 1).eventually hu0,
    (tendsto_add_atTop_nat 2).eventually hu0] with n hn h0 h1 h2
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm,
    dist_comm, dist_eq_norm]
  have hstep : f (n + 2) / u (n + 2) - f (n + 1) / u (n + 1) =
      (b (n + 1) - u (n + 2) / u (n + 1)) / (u (n + 2) / u (n + 1)) *
        (f (n + 1) / u (n + 1) - f n / u n) := by
    field_simp
    rw [hf.add_two, hu.add_two]
    ring
  exact (congrArg norm hstep).trans_le ((norm_mul_le _ _).trans (by gcongr))

/-- If the ratios of a solution `f` tend to `ρ₁` and `bₙ → ρ₁ + ρ₂` with `ρ₂ ≠ 0`, a zero of `f` of
large index is followed by another one: otherwise the next ratio would be `bₙ₊₁`. -/
private theorem eventually_eq_zero_imp (hf : IsRecurrenceSolution a b f) (hρ₂ : ρ₂ ≠ 0)
    (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (hr : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₁)) :
    ∀ᶠ n in atTop, f n = 0 → f (n + 1) = 0 := by
  have hlim := (hb.comp (tendsto_add_atTop_nat 1)).sub (hr.comp (tendsto_add_atTop_nat 1))
  rw [add_sub_cancel_left] at hlim
  filter_upwards [hlim.eventually_ne hρ₂] with n hn h0
  by_contra h1
  refine hn ?_
  rw [Function.comp_apply, Function.comp_apply, hf.add_two, h0, mul_zero, add_zero,
    mul_div_cancel_right₀ _ h1, sub_self]

/-- If the ratios of two solutions both tend to the root `ρ₁` of smaller modulus, their Casoratian
vanishes at some index. Otherwise the difference of the ratios would tend to `0`, while its norm
eventually does not decrease. -/
theorem IsRecurrenceSolution.exists_casoratian_eq_zero
    (hf : IsRecurrenceSolution a b f) (hu : IsRecurrenceSolution a b u)
    (hρ : ‖ρ₁‖ < ‖ρ₂‖) (hb : Tendsto b atTop (𝓝 (ρ₁ + ρ₂)))
    (hrf : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 ρ₁))
    (hru : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 ρ₁)) :
    ∃ n, f n * u (n + 1) - f (n + 1) * u n = 0 := by
  have hρ₂ : ρ₂ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hρ)
  by_contra! hW
  have hne : ∀ᶠ n in atTop, f n ≠ 0 ∧ u n ≠ 0 := by
    filter_upwards [eventually_eq_zero_imp hf hρ₂ hb hrf,
      eventually_eq_zero_imp hu hρ₂ hb hru] with n hfz huz
    exact ⟨fun h => hW n (by rw [h, hfz h, zero_mul, zero_mul, sub_zero]),
      fun h => hW n (by rw [h, huz h, mul_zero, mul_zero, sub_zero])⟩
  have hlim : Tendsto (fun n => b (n + 1) - u (n + 2) / u (n + 1)) atTop (𝓝 ρ₂) := by
    simpa using (hb.comp (tendsto_add_atTop_nat 1)).sub (hru.comp (tendsto_add_atTop_nat 1))
  set d : ℕ → 𝕜 := fun n => u (n + 1) / u n - f (n + 1) / f n with hd
  have hd0 : Tendsto d atTop (𝓝 0) := by simpa using hru.sub hrf
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hne.and (hrf.norm.eventually_lt hlim.norm hρ))
  have hmono (n : ℕ) (hn : N ≤ n) : ‖d n‖ ≤ ‖d (n + 1)‖ := by
    obtain ⟨⟨hfn, hun⟩, hlt⟩ := hN n hn
    obtain ⟨⟨hfn', hun'⟩, -⟩ := hN (n + 1) (hn.trans n.le_succ)
    have hstep : f (n + 1) / f n * d (n + 1) = (b (n + 1) - u (n + 2) / u (n + 1)) * d n := by
      simp only [hd]
      field_simp
      rw [hf.add_two, hu.add_two]
      ring
    have hnorm := congrArg norm hstep
    rw [norm_mul, norm_mul] at hnorm
    by_contra! h
    exact absurd hnorm (mul_lt_mul'' hlt h (norm_nonneg _) (norm_nonneg _)).ne
  have hle (n : ℕ) (hn : N ≤ n) : ‖d N‖ ≤ ‖d n‖ := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hmono n hn)
  have hdN : d N = 0 := norm_le_zero_iff.1
    (by simpa using ge_of_tendsto hd0.norm (eventually_atTop.2 ⟨N, hle⟩))
  obtain ⟨⟨hfN, huN⟩, -⟩ := hN N le_rfl
  apply hW N
  linear_combination (div_eq_div_iff huN hfN).1 (sub_eq_zero.1 hdN)

end TauCeti
