/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Summable real powers

A nonnegative family `f` with a summable positive power `f ^ p` tends to `0` along the cofinite
filter, since its terms are the `p`-th roots of a summable family.

Dually, a family `a` with a summable negative power `a ^ r` tends to infinity along the cofinite
filter once it is positive outside a finite set. So `c + a i ~ a i` for every constant `c`, and
`(c + a i) ^ r` is summable as well (`Summable.const_add_rpow`).

For `e < -1`, every constant multiple of the shifted `p`-series `(n + 1) ^ e` over `ℕ` has a
finite sum of nonnegative parts in `ℝ≥0∞`. This is the form of a summable majorant for tail
probabilities decaying polynomially in a sequence index. A union bound over `N ^ (q + 1)` choices
of `q` events, each with the Markov tail `C / (N ^ a) ^ m`, takes this form through the identity
`N ^ (q + 1) * (C / (N ^ a) ^ m) ^ q = C ^ q * N ^ (q + 1 - a m q)` for `N > 0`.

A sequence with a uniform bound `f j ≤ a < 1` and polynomial decay `f j ≤ C (j + 1)^{-r}`,
`r > 0`, has `∑ⱼ f j ^ τ ≤ 1` for a large enough exponent `τ`: by the `p`-series bound the sum is
finite at `τ₀ = 2 / r`, and each further unit of exponent multiplies it by at most `a`.

## Main results

* `TauCeti.tendsto_cofinite_zero_of_summable_rpow` — a nonnegative family with a summable positive
  power tends to `0`.
* `Summable.const_add_rpow` — if `∑ a i ^ r` converges for `r ≤ 0` and `a` is positive
  outside a finite set, so does `∑ (c + a i) ^ r` for every real `c`.
* `TauCeti.tsum_ofReal_mul_natCast_add_one_rpow_lt_top` —
  `∑' n : ℕ, ENNReal.ofReal (C * (n + 1) ^ e) < ∞` for `e < -1`.
* `TauCeti.exists_tsum_rpow_le_one` — a sequence with `f j ≤ a < 1` and polynomial decay
  `f j ≤ C (j + 1)^{-r}` has `∑ⱼ f j ^ τ ≤ 1` for some `τ ≥ 0`.
* `TauCeti.pow_add_one_mul_div_rpow_pow_pow` —
  `N ^ (q + 1) * (C / (N ^ a) ^ m) ^ q = C ^ q * N ^ (q + 1 - a m q)` for `N > 0`.
-/

public section

namespace TauCeti

/-- A nonnegative family `f` with `f ^ p` summable for some `0 < p` tends to `0` along the
cofinite filter. -/
theorem tendsto_cofinite_zero_of_summable_rpow {ι : Type*} {f : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : ∀ i, 0 ≤ f i) (h : Summable fun i ↦ f i ^ p) :
    Filter.Tendsto f Filter.cofinite (nhds 0) := by
  have h' := h.tendsto_cofinite_zero.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.2 hp.le))
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at h'
  exact h'.congr fun i ↦ Real.rpow_rpow_inv (hf i) hp.ne'

/-- **Shifted bases keep nonpositive powers summable.** If `a i ^ r` is summable for some `r ≤ 0`
and `a` is positive outside a finite set (eventually positive along the cofinite filter), then
`(c + a i) ^ r` is summable for every real `c`.

Mathlib's `Real.summable_one_div_nat_add_rpow` is the analogous shift for `|n + a| ^ (-s)` over
`n : ℕ`, where the base `n` visibly tends to infinity. Here the index type is arbitrary, and the
growth `a i → ∞` that makes `c + a i ~ a i` is derived from the summability of `a i ^ r`. -/
theorem _root_.Summable.const_add_rpow {ι : Type*} {a : ι → ℝ} {r : ℝ}
    (h : Summable fun i ↦ a i ^ r) (hr : r ≤ 0) (ha : ∀ᶠ i in Filter.cofinite, 0 < a i)
    (c : ℝ) : Summable fun i ↦ (c + a i) ^ r := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa only [Real.rpow_zero] using h
  -- Summability forces `a i ^ r → 0⁺`, so `a i = (a i ^ r) ^ r⁻¹ → ∞` as `r⁻¹ < 0`.
  have htop : Filter.Tendsto a Filter.cofinite Filter.atTop := by
    have h0 : Filter.Tendsto (fun i ↦ a i ^ r) Filter.cofinite (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨h.tendsto_cofinite_zero,
        ha.mono fun i hi ↦ Real.rpow_pos_of_pos hi r⟩
    refine ((tendsto_rpow_neg_nhdsGT_zero (inv_lt_zero.2 hr)).comp h0).congr' ?_
    filter_upwards [ha] with i hi
    exact Real.rpow_rpow_inv hi.le hr.ne
  -- So `c + a i ~ a i`, hence `(c + a i) ^ r =Θ a i ^ r`.
  have hequiv : Asymptotics.IsEquivalent Filter.cofinite (fun i ↦ c + a i) a :=
    Asymptotics.IsEquivalent.refl.const_add_of_norm_tendsto_atTop
      (tendsto_norm_atTop_atTop.comp htop)
  refine summable_of_isBigO h (hequiv.isTheta.rpow ?_ (ha.mono fun i hi ↦ hi.le)).1
  filter_upwards [htop.eventually_ge_atTop (-c)] with i hi
  exact neg_le_iff_add_nonneg'.1 hi

open scoped ENNReal in
/-- For `e < -1`, a constant multiple of the shifted real `p`-series `(n + 1) ^ e` has a finite
sum of nonnegative parts in `ℝ≥0∞`. The constant may be negative. -/
theorem tsum_ofReal_mul_natCast_add_one_rpow_lt_top (C : ℝ) {e : ℝ} (he : e < -1) :
    ∑' n : ℕ, ENNReal.ofReal (C * ((n : ℝ) + 1) ^ e) < ∞ := by
  have hsum := ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 he)).mul_left C
  simpa only [Nat.cast_add, Nat.cast_one] using hsum.tsum_ofReal_lt_top

open Filter in
open scoped ENNReal Topology in
/-- A real sequence below some `a < 1` with polynomial decay `f j ≤ C (j + 1)^{-r}`, `r > 0`, has
`∑ⱼ f j ^ τ ≤ 1` in `ℝ≥0∞` for some `τ ≥ 0`, counting negative terms as `0`. -/
theorem exists_tsum_rpow_le_one {f : ℕ → ℝ} {a : ℝ} (ha : a < 1) (hle : ∀ j, f j ≤ a) {r C : ℝ}
    (hr : 0 < r) (hC : ∀ j : ℕ, f j ≤ C * ((j : ℝ) + 1) ^ (-r)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∑' j, ENNReal.ofReal (f j) ^ τ ≤ 1 := by
  -- The sum is finite for `τ₀ = 2 / r`, and raising the exponent to `τ₀ + m` multiplies it by
  -- at most `a ^ m`.
  set τ₀ := 2 / r with hτ₀
  have hτ₀0 : 0 ≤ τ₀ := by positivity
  set C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  -- The terms `f j ^ τ₀` are dominated by the summable `C₀^τ₀ (j + 1)^{-2}`.
  have hdom : ∀ j : ℕ, ENNReal.ofReal (f j) ^ τ₀ ≤
      ENNReal.ofReal (C₀ ^ τ₀ * ((j : ℝ) + 1) ^ (-2 : ℝ)) := fun j ↦ by
    calc ENNReal.ofReal (f j) ^ τ₀ ≤ ENNReal.ofReal (C₀ * ((j : ℝ) + 1) ^ (-r)) ^ τ₀ := by
          gcongr
          exact (hC j).trans (by gcongr; exact le_max_left _ _)
      _ = ENNReal.ofReal (C₀ ^ τ₀ * ((j : ℝ) + 1) ^ (-2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀ (by positivity)) hτ₀0,
          Real.mul_rpow hC₀ (by positivity), ← Real.rpow_mul (by positivity), hτ₀]
        congr 3
        field_simp
  have hS₀ : ∑' j, ENNReal.ofReal (f j) ^ τ₀ ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_ofReal_mul_natCast_add_one_rpow_lt_top _ (by norm_num)).ne
      (tsum_le_tsum hdom)
  -- Choose `m` with `a ^ m ∑ⱼ f j ^ τ₀ ≤ 1`.
  have hlim : Tendsto (fun m : ℕ ↦ (∑' j, ENNReal.ofReal (f j) ^ τ₀) *
      ENNReal.ofReal a ^ m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.ofReal_lt_one.2 ha)) (Or.inr hS₀)
  obtain ⟨m, hm⟩ := (hlim.eventually (eventually_le_nhds zero_lt_one)).exists
  refine ⟨τ₀ + m, by positivity, le_trans ?_ hm⟩
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun j ↦ ?_
  rw [ENNReal.rpow_add_of_nonneg _ _ hτ₀0 (Nat.cast_nonneg m), ENNReal.rpow_natCast]
  gcongr
  exact hle j

/-- For `N > 0`, `N ^ (q + 1) * (C / (N ^ a) ^ m) ^ q = C ^ q * N ^ (q + 1 - a m q)`. This writes a
union bound over `N ^ (q + 1)` choices of `q` events, each with the Markov tail `C / (N ^ a) ^ m`,
as a single real power of `N`. -/
theorem pow_add_one_mul_div_rpow_pow_pow {N : ℝ} (hN : 0 < N) (C a : ℝ) (m q : ℕ) :
    N ^ (q + 1) * (C / (N ^ a) ^ m) ^ q = C ^ q * N ^ ((q : ℝ) + 1 - a * m * q) := by
  rw [div_pow, ← pow_mul, ← Real.rpow_natCast N (q + 1), ← Real.rpow_mul_natCast hN.le,
    mul_div_left_comm, ← Real.rpow_sub hN]
  push_cast
  ring_nf

end TauCeti
