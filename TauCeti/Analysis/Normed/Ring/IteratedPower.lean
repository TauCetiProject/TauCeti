/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Ultrametric contraction and convergence of iterated powers

In an ultrametric seminormed ring `R`, commuting elements `x` and `y` in the closed unit ball
satisfy `‖x ^ q - y ^ q‖ ≤ max ‖x - y‖ ‖(q : R)‖ * ‖x - y‖`
(`TauCeti.norm_pow_sub_pow_le_mul_max`). Iterating `n` times gives the exponential contraction
`‖x ^ q ^ n - y ^ q ^ n‖ ≤ max ‖x - y‖ ‖(q : R)‖ ^ n * ‖x - y‖`
(`TauCeti.norm_pow_pow_sub_pow_pow_le`).

Consequently, whenever `‖(q : R)‖ < 1`, `‖y‖ ≤ 1`, `y ^ q = y`, and `‖x - y‖ < 1`, the iterated
powers `x ^ q ^ n` converge to `y` as `n → ∞` (`TauCeti.tendsto_pow_pow_of_norm_sub_lt_one`), and
in particular when `‖1‖ = 1`, `u ^ q ^ n → 1` whenever `‖u - 1‖ < 1`
(`TauCeti.tendsto_pow_pow_one_of_norm_sub_one_lt_one`).

## Main results

* `TauCeti.norm_pow_sub_pow_le_mul_max`:
  `‖x ^ q - y ^ q‖ ≤ max ‖x - y‖ ‖(q : R)‖ * ‖x - y‖` for commuting `x, y` with `‖x‖, ‖y‖ ≤ 1`.
* `TauCeti.norm_pow_pow_sub_pow_pow_le`:
  `‖x ^ q ^ n - y ^ q ^ n‖ ≤ max ‖x - y‖ ‖(q : R)‖ ^ n * ‖x - y‖`.
* `TauCeti.tendsto_pow_pow_of_norm_sub_lt_one`:
  `x ^ q ^ n → y` when `Commute x y`, `‖y‖ ≤ 1`, `‖x - y‖ < 1`, `‖(q : R)‖ < 1`, and `y ^ q = y`.
* `TauCeti.tendsto_pow_pow_one_of_norm_sub_one_lt_one`:
  `u ^ q ^ n → 1` when `‖1‖ = 1`, `‖u - 1‖ < 1`, and `‖(q : R)‖ < 1`.

## Provenance

Adapted from `New.tendsto_pow_pow_of_norm_sub_one_lt` and `New.tendsto_pow_pow_of_residue_eq` in
`grh/src/Lib/General/NumberTheory/PadicLimitsValuation.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ_[p]` and `p ∣ q` to arbitrary ultrametric seminormed rings with `‖(q : R)‖ < 1`,
and strengthened with explicit quantitative power-difference bounds.
-/

public section

namespace TauCeti

variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R]

private theorem norm_pow_sub_pow_le_norm_sub {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp only [pow_zero, sub_self, norm_zero, norm_nonneg]
  | succ n ih =>
    have hsplit : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul, sub_add_sub_cancel]
    rw [hsplit]
    have h1 : ‖x * (x ^ n - y ^ n)‖ ≤ ‖x - y‖ :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans ih)
    have h2 : ‖(x - y) * y ^ n‖ ≤ ‖x - y‖ :=
      (norm_mul_pow_le (x - y) y n).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg y) hy))
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

/-- In an ultrametric seminormed ring, commuting elements `x, y` in the closed unit ball satisfy
`‖x ^ q - y ^ q‖ ≤ max ‖x - y‖ ‖(q : R)‖ * ‖x - y‖`. -/
theorem norm_pow_sub_pow_le_mul_max {x y : R} (hxy : Commute x y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (q : ℕ) : ‖x ^ q - y ^ q‖ ≤ max ‖x - y‖ ‖(q : R)‖ * ‖x - y‖ := by
  rcases q with _ | q
  · simp only [pow_zero, sub_self, norm_zero, Nat.cast_zero, norm_nonneg, sup_of_le_left]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsplit : ∑ i ∈ Finset.range (q + 1), x ^ i * y ^ (q - i) =
      (∑ i ∈ Finset.range (q + 1), (x ^ i - y ^ i) * y ^ (q - i)) +
        ((q + 1 : ℕ) : R) * y ^ q := by
    have hy_sum : ∑ i ∈ Finset.range (q + 1), y ^ i * y ^ (q - i) = ((q + 1 : ℕ) : R) * y ^ q := by
      have hterm : ∀ i ∈ Finset.range (q + 1), y ^ i * y ^ (q - i) = y ^ q := fun i hi ↦ by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [sub_mul, Finset.sum_sub_distrib, hy_sum, sub_add_cancel]
  have hsum1 : ‖∑ i ∈ Finset.range (q + 1), (x ^ i - y ^ i) * y ^ (q - i)‖ ≤ ‖x - y‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦
      (norm_mul_pow_le _ y _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg y) hy)) |>.trans
        (norm_pow_sub_pow_le_norm_sub hx hy i)
  have hsum2 : ‖((q + 1 : ℕ) : R) * y ^ q‖ ≤ ‖((q + 1 : ℕ) : R)‖ :=
    (norm_mul_pow_le _ y q).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg y) hy))
  have htot : ‖∑ i ∈ Finset.range (q + 1), x ^ i * y ^ (q - i)‖ ≤
      max ‖x - y‖ ‖((q + 1 : ℕ) : R)‖ := by
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hsum1 hsum2)
  rw [← hxy.geom_sum₂_mul (q + 1)]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right htot (norm_nonneg _))

/-- Iterating `TauCeti.norm_pow_sub_pow_le_mul_max`: in an ultrametric seminormed ring, commuting
elements `x, y` in the closed unit ball satisfy
`‖x ^ q ^ n - y ^ q ^ n‖ ≤ max ‖x - y‖ ‖(q : R)‖ ^ n * ‖x - y‖`. -/
theorem norm_pow_pow_sub_pow_pow_le {x y : R} (hxy : Commute x y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (q n : ℕ) : ‖x ^ q ^ n - y ^ q ^ n‖ ≤ max ‖x - y‖ ‖(q : R)‖ ^ n * ‖x - y‖ := by
  rcases q with _ | q
  · rcases n with _ | n
    · simp only [pow_zero, pow_one, one_mul, le_rfl]
    · simp only [zero_pow n.succ_ne_zero, pow_zero, sub_self, norm_zero]
      exact mul_nonneg (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _) (norm_nonneg _)
  induction n with
  | zero => simp only [pow_zero, pow_one, one_mul, le_rfl]
  | succ n ih =>
    have hpos : 0 < (q + 1) ^ n := pow_pos (Nat.succ_pos q) n
    have hxpow : ‖x ^ (q + 1) ^ n‖ ≤ 1 :=
      (norm_pow_le' x hpos).trans (pow_le_one₀ (norm_nonneg x) hx)
    have hypow : ‖y ^ (q + 1) ^ n‖ ≤ 1 :=
      (norm_pow_le' y hpos).trans (pow_le_one₀ (norm_nonneg y) hy)
    have hstep := norm_pow_sub_pow_le_mul_max (hxy.pow_pow _ _) hxpow hypow (q + 1)
    have hih1 : ‖x ^ (q + 1) ^ n - y ^ (q + 1) ^ n‖ ≤ ‖x - y‖ :=
      norm_pow_sub_pow_le_norm_sub hx hy ((q + 1) ^ n)
    rw [pow_succ (q + 1) n, pow_mul, pow_mul, pow_succ' _ n, mul_assoc]
    exact hstep.trans (mul_le_mul (max_le_max hih1 le_rfl) ih (norm_nonneg _) (by positivity))

/-- In an ultrametric seminormed ring, if `x` and `y` commute, `‖y‖ ≤ 1`, `‖x - y‖ < 1`,
`‖(q : R)‖ < 1`, and `y ^ q = y`, then `x ^ q ^ n → y` as `n → ∞`. -/
theorem tendsto_pow_pow_of_norm_sub_lt_one {x y : R} (hxy : Commute x y) (hy : ‖y‖ ≤ 1)
    (hsub : ‖x - y‖ < 1) {q : ℕ} (hq : ‖(q : R)‖ < 1) (hyq : y ^ q = y) :
    Filter.Tendsto (fun n : ℕ ↦ x ^ q ^ n) Filter.atTop (nhds y) := by
  have hx : ‖x‖ ≤ 1 := by
    rw [← sub_add_cancel x y]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsub.le hy)
  have hy_pow (n : ℕ) : y ^ q ^ n = y := by
    induction n with
    | zero => simp only [pow_zero, pow_one]
    | succ n ih => rw [pow_succ, pow_mul, ih, hyq]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ max ‖x - y‖ ‖(q : R)‖ ^ n * ‖x - y‖)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · simpa only [hy_pow n] using norm_pow_pow_sub_pow_pow_le hxy hx hy q n
  · have hlt : max ‖x - y‖ ‖(q : R)‖ < 1 := max_lt hsub hq
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).mul_const ‖x - y‖

/-- In an ultrametric seminormed ring with `‖1‖ = 1`, if `‖u - 1‖ < 1` and `‖(q : R)‖ < 1`, then
`u ^ q ^ n → 1` as `n → ∞`. -/
theorem tendsto_pow_pow_one_of_norm_sub_one_lt_one [NormOneClass R] {u : R} (hu : ‖u - 1‖ < 1)
    {q : ℕ} (hq : ‖(q : R)‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ u ^ q ^ n) Filter.atTop (nhds 1) :=
  tendsto_pow_pow_of_norm_sub_lt_one (Commute.one_right u) norm_one.le hu hq (one_pow q)

end TauCeti
