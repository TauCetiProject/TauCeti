/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.MeanInequalities.Young
import TauCeti.Analysis.SpecialFunctions.Pow.Absorb
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Hardy's inequality for finite sections and series

For `p > 1`, real numbers `aₙ ≥ 0` and every `N`, the averages `αₙ = (a₀ + ⋯ + aₙ) / (n + 1)`
satisfy

`∑_{n < N} αₙ ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`.

Only the terms `aₙ` with `n < N` enter, so nonnegativity is needed only for them.
For a nonzero nonnegative sequence with finite `∑ₙ aₙ ^ p`, the series `∑ₙ αₙ ^ p` is finite
and strictly less than `(p / (p - 1)) ^ p ∑ₙ aₙ ^ p`. The real form is
`TauCeti.tsum_hardy_lt_real` and the extended nonnegative real form is `TauCeti.tsum_hardy_lt`.
That the constant `(p / (p - 1)) ^ p` is best possible is proved in
`TauCeti.Analysis.Inequalities.Hardy.BestConstant`.

## Main results

* `TauCeti.sum_range_hardy_rpow_le_mul_sum`: Elliott's telescoped inequality
  `(p - 1) ∑_{n < N} αₙ ^ p ≤ p ∑_{n < N} aₙ αₙ ^ (p - 1)` for `p ≥ 0` when `aₙ ≥ 0` for `n < N`.
* `TauCeti.sum_range_hardy_le`: Hardy's inequality for finite sections, for `a` nonnegative.
* `TauCeti.sum_range_hardy_le_of_forall_mem_range`: the same inequality when `aₙ ≥ 0` only for
  `n < N`.
* `TauCeti.tsum_hardy_lt_real`: summability and the strict Hardy bound for real series.
* `TauCeti.tsum_hardy_lt`: strict Hardy inequality for nonzero sequences in `ℝ≥0∞` whose
  `p`-th powers have finite sum.
* `TauCeti.tsum_hardy_le`: Hardy's inequality for every sequence in `ℝ≥0∞`.

## Proof route

Elliott's proof. Writing `aₙ = (n + 1) αₙ - n αₙ₋₁` and applying the weighted AM–GM inequality
(`Real.geom_mean_le_arith_mean2_weighted`) to `αₙ ^ p` and `αₙ₋₁ ^ p` with weights
`(p - 1) / p` and `1 / p` gives
`(p - 1) αₙ ^ p - p aₙ αₙ ^ (p - 1) ≤ n αₙ₋₁ ^ p - (n + 1) αₙ ^ p`. Summing over `n < N`, the right
side telescopes to `-N α_{N-1} ^ p ≤ 0`, so `(p - 1) ∑ αₙ ^ p ≤ p ∑ aₙ αₙ ^ (p - 1)`. Hölder's
inequality (`Real.inner_le_Lp_mul_Lq_of_nonneg`) with the exponents `p` and `p / (p - 1)` bounds
the right side by `p (∑ aₙ ^ p) ^ (1 / p) (∑ αₙ ^ p) ^ ((p - 1) / p)`, and absorbing the factor
`(∑ αₙ ^ p) ^ ((p - 1) / p)` (`Real.le_rpow_mul_of_le_mul_rpow_mul_rpow`) gives the result.
For the series, normalize `α` by `p / (p - 1)`. The normalized average is strictly below `a`
at its first nonzero term, making Young's inequality (`Real.young_inequality_of_nonneg`)
strict there.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  equation (9.8.4), p. 241, in Elliott's proof of Theorem 326, pp. 240–241.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

/-- Elliott's pointwise step. With `αₙ = (a₀ + ⋯ + aₙ) / (n + 1)` and `aₖ ≥ 0` for `k ≤ n`,
`(p - 1) αₙ ^ p - p aₙ αₙ ^ (p - 1) ≤ n αₙ₋₁ ^ p - (n + 1) αₙ ^ p`, where `n - 1` is truncated
subtraction (the term `n αₙ₋₁ ^ p` vanishes at `n = 0`). -/
private theorem hardy_step {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (n : ℕ) (ha : ∀ k ≤ n, 0 ≤ a k) :
    (p - 1) * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p -
        p * (a n * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1)) ≤
      (n : ℝ) * ((∑ k ∈ range (n - 1 + 1), a k) / (((n - 1 : ℕ) : ℝ) + 1)) ^ p -
        ((n : ℝ) + 1) * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 ≤ (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) :=
    div_nonneg (sum_nonneg fun k hk ↦ ha k (by have := mem_range.1 hk; omega)) (by positivity)
  have hy0 : 0 ≤ (∑ k ∈ range (n - 1 + 1), a k) / (((n - 1 : ℕ) : ℝ) + 1) :=
    div_nonneg (sum_nonneg fun k hk ↦ ha k (by have := mem_range.1 hk; omega)) (by positivity)
  generalize hx : (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) = x at hx0 ⊢
  generalize hy : (∑ k ∈ range (n - 1 + 1), a k) / (((n - 1 : ℕ) : ℝ) + 1) = y at hy0 ⊢
  -- `aₙ = (n + 1) x - n y`.
  have han : a n = ((n : ℝ) + 1) * x - n * y := by
    rw [← hx, ← hy]
    rcases n with _ | m
    · simp
    · have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, sum_range_succ (n := m + 1)]
      push_cast
      field_simp
      ring
  have hsplit : x ^ p = x ^ (p - 1) * x := by
    have h := Real.rpow_add' hx0 (show (p - 1) + 1 ≠ 0 by linarith)
    rwa [sub_add_cancel, Real.rpow_one] at h
  -- Young's inequality `p x ^ (p - 1) y ≤ (p - 1) x ^ p + y ^ p`.
  have hyoung := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p - 1) / p) (w₂ := 1 / p)
    (p₁ := x ^ p) (p₂ := y ^ p) (div_nonneg (by linarith) hp0.le) (by positivity)
    (by positivity) (by positivity) (by field_simp; ring)
  have hx' : (x ^ p) ^ ((p - 1) / p) = x ^ (p - 1) := by
    rw [← Real.rpow_mul hx0]; congr 1; field_simp
  have hy' : (y ^ p) ^ (1 / p) = y := by
    rw [← Real.rpow_mul hy0, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [hx', hy'] at hyoung
  have hyoung' : p * (x ^ (p - 1) * y) ≤ (p - 1) * x ^ p + y ^ p := by
    have h := mul_le_mul_of_nonneg_left hyoung hp0.le
    have e : p * ((p - 1) / p * x ^ p + 1 / p * y ^ p) = (p - 1) * x ^ p + y ^ p := by
      field_simp
    linarith
  have key : (p - 1) * x ^ p - p * ((((n : ℝ) + 1) * x - n * y) * x ^ (p - 1)) =
      (p - 1) * x ^ p - p * ((n : ℝ) + 1) * x ^ p + n * (p * (x ^ (p - 1) * y)) := by
    rw [hsplit]; ring
  rw [han, key]
  nlinarith [mul_le_mul_of_nonneg_left hyoung' (Nat.cast_nonneg (α := ℝ) n)]

/-- **Elliott's telescoped inequality.** For `p ≥ 0`, every `N` and real numbers `aₙ` with `aₙ ≥ 0`
for `n < N`, the averages `αₙ = (a₀ + ⋯ + aₙ) / (n + 1)` satisfy
`(p - 1) ∑_{n < N} αₙ ^ p ≤ p ∑_{n < N} aₙ αₙ ^ (p - 1)`. -/
theorem sum_range_hardy_rpow_le_mul_sum {p : ℝ} (hp : 0 ≤ p) {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ range N, 0 ≤ a n) :
    (p - 1) * ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      p * ∑ n ∈ range N, a n * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1) := by
  have hα0 : ∀ n ∈ range N, 0 ≤ (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) := fun n hn ↦
    div_nonneg (sum_nonneg fun k hk ↦ ha k (by simp only [mem_range] at hk hn ⊢; omega))
      (by positivity)
  -- For `p ≤ 1` the left side is `≤ 0` and the right side is `≥ 0`.
  rcases le_or_gt p 1 with hp1 | hp
  · have hL : 0 ≤ ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p :=
      sum_nonneg fun n hn ↦ Real.rpow_nonneg (hα0 n hn) p
    have hR : 0 ≤ ∑ n ∈ range N, a n * ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1) :=
      sum_nonneg fun n hn ↦ mul_nonneg (ha n hn) (Real.rpow_nonneg (hα0 n hn) _)
    nlinarith
  have hsum := sum_le_sum fun n (hn : n ∈ range N) ↦ hardy_step hp n fun k hk ↦
    ha k (mem_range.2 (lt_of_le_of_lt hk (mem_range.1 hn)))
  -- The right sides telescope to `-N α_{N-1} ^ p`.
  have hu := sum_range_sub' (fun n : ℕ ↦
    (n : ℝ) * ((∑ k ∈ range (n - 1 + 1), a k) / (((n - 1 : ℕ) : ℝ) + 1)) ^ p) N
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, zero_mul,
    zero_sub] at hu
  have hrem : 0 ≤ (N : ℝ) * ((∑ k ∈ range (N - 1 + 1), a k) / (((N - 1 : ℕ) : ℝ) + 1)) ^ p := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hα := hα0 (N - 1) (mem_range.2 (by omega))
    exact mul_nonneg (Nat.cast_nonneg N) (Real.rpow_nonneg hα p)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  linarith

/-- **Hardy's inequality for finite sections.** For `p > 1`, real numbers `aₙ ≥ 0` and every `N`,
`∑_{n < N} ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`. -/
theorem sum_range_hardy_le {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, a n ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hα0 : ∀ n, 0 ≤ (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) := fun n ↦
    div_nonneg (sum_nonneg fun k _ ↦ ha k) (by positivity)
  have htel := sum_range_hardy_rpow_le_mul_sum hp0.le (N := N) fun n _ ↦ ha n
  -- Hölder's inequality with the exponents `p` and `p / (p - 1)`.
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (range N) hpq (f := a)
    (g := fun n ↦ ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1)) (fun n _ ↦ ha n)
    (fun n _ ↦ Real.rpow_nonneg (hα0 n) _)
  have hpow : ∀ n, (((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ (p - 1)) ^ (p / (p - 1)) =
      ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p := fun n ↦ by
    rw [← Real.rpow_mul (hα0 n)]; congr 1; field_simp
  have hq : 1 / (p / (p - 1)) = 1 - p⁻¹ := by field_simp
  simp only [hpow, hq, one_div] at hhold
  -- Divide by `p - 1`, then absorb the factor `(∑ αₙ ^ p) ^ (1 - 1/p)`.
  have hdiv := htel.trans (mul_le_mul_of_nonneg_left hhold hp0.le)
  refine Real.le_rpow_mul_of_le_mul_rpow_mul_rpow hp0 (by positivity)
    (sum_nonneg fun n _ ↦ Real.rpow_nonneg (ha n) p) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hp1]
  linarith

/-- **Hardy's inequality for finite sections, local form.** For `p > 1`, every `N` and real
numbers `aₙ` with `aₙ ≥ 0` for `n < N`,
`∑_{n < N} ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} aₙ ^ p`. -/
theorem sum_range_hardy_le_of_forall_mem_range {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ range N, 0 ≤ a n) :
    ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, a n ^ p := by
  -- Apply the global form to `max aₙ 0`, which agrees with `a` below `N`.
  have h := sum_range_hardy_le hp (a := fun k ↦ max (a k) 0) (fun n ↦ le_max_right _ _) N
  have hk : ∀ k < N, max (a k) 0 = a k := fun k hk ↦ max_eq_left (ha k (mem_range.2 hk))
  have hl : ∀ n ∈ range N, ∑ k ∈ range (n + 1), max (a k) 0 = ∑ k ∈ range (n + 1), a k :=
    fun n hn ↦ sum_congr rfl fun k hk' ↦ hk k (by simp only [mem_range] at hn hk'; omega)
  have hr : ∑ n ∈ range N, max (a n) 0 ^ p = ∑ n ∈ range N, a n ^ p :=
    sum_congr rfl fun n hn ↦ by rw [hk n (mem_range.1 hn)]
  rwa [sum_congr rfl fun n hn ↦ by rw [hl n hn], hr] at h

/-- For `p > 1`, the Hardy averages of a nonzero nonnegative real sequence with summable
`p`-th powers also have summable `p`-th powers and satisfy the strict Hardy bound. -/
theorem tsum_hardy_lt_real {p : ℝ} (hp : 1 < p)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hne : a ≠ 0) (hs : Summable (fun n ↦ a n ^ p)) :
    Summable (fun n ↦ ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p) ∧
    (∑' n, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p) <
      (p / (p - 1)) ^ p * ∑' n, a n ^ p := by
  classical
  let C : ℝ := p / (p - 1)
  let α (n : ℕ) : ℝ := (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)
  let b (n : ℕ) : ℝ := α n / C
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hC : 1 < C := (one_lt_div hp1).2 (by linarith)
  have hc : 0 < C := zero_lt_one.trans hC
  have hα (n : ℕ) : C * b n = α n := mul_div_cancel₀ _ hc.ne'
  have hb (n : ℕ) : 0 ≤ b n :=
    div_nonneg (div_nonneg (sum_nonneg fun k _ ↦ ha k) (by positivity)) hc.le
  have hex : ∃ n, a n ≠ 0 := Function.ne_iff.mp hne
  let m := Nat.find hex
  have hm : 0 < a m := lt_of_le_of_ne (ha m) (Nat.find_spec hex).symm
  have hfirst : ∑ k ∈ range m, a k = 0 :=
    sum_eq_zero fun k hk ↦ not_not.mp (Nat.find_min hex (mem_range.mp hk))
  have hαm : α m ≤ a m := by
    dsimp only [α]
    rw [sum_range_succ, hfirst, zero_add]
    exact div_le_self hm.le (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have hlt : b m < a m := (div_lt_iff₀ hc).2 (hαm.trans_lt (lt_mul_of_one_lt_right hm hC))
  have hab : a ≠ b := Function.ne_iff.mpr ⟨m, hlt.ne'⟩
  have hsplit : C ^ p = C * C ^ (p - 1) := by
    rw [Real.rpow_sub_one hc.ne', mul_div_cancel₀ _ hc.ne']
  have hfinite (N : ℕ) : ∑ n ∈ range N, b n ^ p ≤ ∑ n ∈ range N, a n * b n ^ (p - 1) := by
    have ht : (p - 1) * (∑ n ∈ range N, α n ^ p) ≤
        p * (∑ n ∈ range N, a n * α n ^ (p - 1)) :=
      sum_range_hardy_rpow_le_mul_sum hp0.le fun n _ ↦ ha n
    simp_rw [← hα, Real.mul_rpow hc.le (hb _), mul_left_comm (a _), ← mul_sum] at ht
    have hpc : (p - 1) * C = p := by dsimp only [C]; field_simp
    rw [hsplit, ← mul_assoc, ← mul_assoc, hpc, mul_assoc] at ht
    exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hc _)).mp
      ((mul_le_mul_iff_right₀ hp0).mp ht)
  obtain ⟨hsb, hsum⟩ := Real.summable_rpow_and_tsum_lt_of_sum_range_le_mul_rpow
    hp ha hb hs hab hfinite
  have hpow (n : ℕ) : α n ^ p = C ^ p * b n ^ p := by
    rw [← hα, Real.mul_rpow hc.le (hb n)]
  have hsα : Summable (fun n ↦ α n ^ p) := by simpa only [hpow] using hsb.mul_left (C ^ p)
  have hltα : (∑' n, α n ^ p) < C ^ p * ∑' n, a n ^ p := by
    simpa only [hpow, tsum_mul_left] using mul_lt_mul_of_pos_left hsum (Real.rpow_pos_of_pos hc p)
  exact ⟨hsα, hltα⟩

/-- **Strict Hardy inequality for series.** For `p > 1`, a nonzero sequence in `ℝ≥0∞` with
finite sum of `p`-th powers satisfies the strict Hardy bound. See Hardy–Littlewood–Pólya,
*Inequalities*, Theorem 326. -/
theorem tsum_hardy_lt {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ≥0∞} (hne : a ≠ 0)
    (hs : (∑' n, a n ^ p) ≠ ⊤) :
    (∑' n : ℕ, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ≥0∞) + 1)) ^ p) <
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' n, a n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hterm (n : ℕ) : a n ^ p ≠ ⊤ :=
    ((le_tsum (fun n ↦ a n ^ p) n).trans_lt hs.lt_top).ne
  have ha (n : ℕ) : a n ≠ ⊤ := by
    exact fun hn ↦ hterm n ((ENNReal.rpow_eq_top_iff_of_pos hp0).2 hn)
  let b (n : ℕ) : ℝ := (a n).toReal
  have hb (n : ℕ) : 0 ≤ b n := ENNReal.toReal_nonneg
  have hbne : b ≠ 0 := by
    obtain ⟨n, hn⟩ : ∃ n, a n ≠ 0 := Function.ne_iff.mp hne
    exact Function.ne_iff.mpr ⟨n, (ENNReal.toReal_pos hn (ha n)).ne'⟩
  have hsb : Summable (fun n ↦ b n ^ p) := by
    simpa only [← ENNReal.toReal_rpow] using ENNReal.summable_toReal hs
  obtain ⟨hsα, hlt⟩ := tsum_hardy_lt_real hp hb hbne hsb
  let α (n : ℕ) : ℝ := (∑ k ∈ range (n + 1), b k) / ((n : ℝ) + 1)
  have hα (n : ℕ) : 0 ≤ α n := div_nonneg (sum_nonneg fun k _ ↦ hb k) (by positivity)
  have hcast (n : ℕ) :
      ENNReal.ofReal (α n ^ p) = ((∑ k ∈ range (n + 1), a k) / ((n : ℝ≥0∞) + 1)) ^ p := by
    dsimp only [α]
    rw [ENNReal.ofReal_sum_range_div_rpow hp0.le fun k _ ↦ hb k]
    simp only [b, ENNReal.ofReal_toReal (ha _)]
  have hbcast (n : ℕ) : ENNReal.ofReal (b n ^ p) = a n ^ p := by
    simpa only [← ENNReal.toReal_rpow] using ENNReal.ofReal_toReal (hterm n)
  simp_rw [← hcast, ← hbcast]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hα n) _) hsα,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (hb n) _) hsb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (tsum_nonneg fun n ↦
    Real.rpow_nonneg (hα n) _)).2 hlt

/-- **Hardy's inequality for series.** For `p > 1` and every sequence in `ℝ≥0∞`,
`∑ₙ ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑ₙ aₙ ^ p`. -/
theorem tsum_hardy_le {p : ℝ} (hp : 1 < p) (a : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ≥0∞) + 1)) ^ p) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' n, a n ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_ne a 0 with rfl | hne
  · simp [ENNReal.zero_rpow_of_pos hp0]
  rcases eq_or_ne (∑' n, a n ^ p) ⊤ with hs | hs
  · rw [hs, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
      (div_pos hp0 (sub_pos.2 hp)) p)).ne']
    exact le_top
  exact (tsum_hardy_lt hp hne hs).le

end TauCeti
