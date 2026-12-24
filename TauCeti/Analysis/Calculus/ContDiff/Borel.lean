/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Borel summation with parameters

Borel's lemma produces a smooth function of a real variable `t` with prescribed derivatives at
`t = 0`. This file proves the version in which the derivatives are smooth compactly supported
functions `a m : E → F` on a normed space. The solution is a series `∑ₘ cₘ(t) • a m x`, where `cₘ`
is a cutoff of `t ^ m / m!` near `t = 0`: its derivatives at `0` vanish except for the one of order
`m`, which is `1`. Shrinking the support of `cₘ` makes the derivatives of order less than `m` of the
`m`-th term as small as desired, so the series converges together with all its derivatives.

## Main results

* `TauCeti.exists_contDiff_norm_iteratedFDeriv_smul_le`: the cutoffs making one term small.
* `TauCeti.exists_contDiff_hasSum_iteratedFDeriv_smul`: the series is smooth and can be
  differentiated term by term. In particular its derivatives in `t` at `t = 0` are the functions
  `a m`, and its derivatives along any curve can be computed term by term.

The version for functions on a manifold, without assumptions on their supports, is
`TauCeti.exists_contMDiff_iteratedDeriv_fst_eq`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 1.2.6.
-/

public section

open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **One term of Borel's series.** For a smooth compactly supported function `a` and an order `k`,
there is a smooth function `c` on `ℝ`, supported in any prescribed neighbourhood of `0`, whose
derivatives at `0` vanish except for that of order `k`, which is `1`, and for which the derivatives
of `(t, x) ↦ c t • a x` of orders less than `k` are uniformly as small as desired. -/
theorem exists_contDiff_norm_iteratedFDeriv_smul_le (k : ℕ) {a : E → F} (ha : ContDiff ℝ ∞ a)
    (hs : HasCompactSupport a) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ (∀ t, δ ≤ |t| → c t = 0) ∧
      (∀ j, iteratedDeriv j c 0 = if j = k then 1 else 0) ∧
      ∀ m < k, ∀ p : ℝ × E, ‖iteratedFDeriv ℝ m (fun p : ℝ × E ↦ c p.1 • a p.2) p‖ ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := hs.exists_bound_iteratedFDeriv ha k
  have hD : 0 < 2 ^ k * (B + 1) := by positivity
  obtain ⟨c, hc, hcs, hcδ, hcε, hcj⟩ :=
    exists_contDiff_iteratedDeriv_eq_ite_norm_iteratedFDeriv_le k (1 : ℝ) hδ (div_pos hε hD)
  refine ⟨c, hc, hcs, hcδ, hcj, fun m hm p ↦ ?_⟩
  have hm' : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  calc ‖iteratedFDeriv ℝ m (fun p : ℝ × E ↦ c p.1 • a p.2) p‖
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun p : ℝ × E ↦ c p.1) p‖ *
          ‖iteratedFDeriv ℝ (m - i) (fun p : ℝ × E ↦ a p.2) p‖ :=
      norm_iteratedFDeriv_smul_le (hc.comp contDiff_fst) (ha.comp contDiff_snd) p hm'
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (ε / (2 ^ k * (B + 1))) * (B + 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ m := Finset.mem_range_succ_iff.1 hi
      have h₁ : ‖iteratedFDeriv ℝ i (fun p : ℝ × E ↦ c p.1) p‖ = ‖iteratedFDeriv ℝ i c p.1‖ :=
        Prod.norm_iteratedFDeriv_comp_fst p
      have h₂ : ‖iteratedFDeriv ℝ (m - i) (fun p : ℝ × E ↦ a p.2) p‖ =
          ‖iteratedFDeriv ℝ (m - i) a p.2‖ := Prod.norm_iteratedFDeriv_comp_snd p
      rw [h₁, h₂]
      gcongr
      · exact hcε i (hi'.trans_lt hm) _
      · exact (hB (m - i) ((m.sub_le i).trans hm.le) _).trans (by linarith)
    _ = 2 ^ m * (ε / (2 ^ k * (B + 1)) * (B + 1)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
      norm_cast
    _ ≤ 2 ^ k * (ε / (2 ^ k * (B + 1)) * (B + 1)) := by
      gcongr
      norm_num
    _ = ε := by field_simp

/-- **Borel summation with parameters.** For smooth compactly supported functions `a m` on a normed
space, there are smooth functions `c m` on `ℝ`, supported in any prescribed neighbourhood of `0`,
such that the derivative of `c m` of order `j` at `0` is `1` for `j = m` and `0` otherwise, and
such that the series `∑ₘ c m t • a m x` is smooth in `(t, x)` and can be differentiated term by term
to every order. -/
theorem exists_contDiff_hasSum_iteratedFDeriv_smul [CompleteSpace F] {a : ℕ → E → F}
    (ha : ∀ m, ContDiff ℝ ∞ (a m)) (hs : ∀ m, HasCompactSupport (a m)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℕ → ℝ → ℝ, (∀ m, ContDiff ℝ ∞ (c m)) ∧ (∀ m t, δ ≤ |t| → c m t = 0) ∧
      (∀ m j, iteratedDeriv j (c m) 0 = if j = m then 1 else 0) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E ↦ ∑' m, c m p.1 • a m p.2) ∧
      ∀ k p, HasSum (fun m ↦ iteratedFDeriv ℝ k (fun p : ℝ × E ↦ c m p.1 • a m p.2) p)
        (iteratedFDeriv ℝ k (fun p : ℝ × E ↦ ∑' m, c m p.1 • a m p.2) p) := by
  choose c hc hcs hcδ hcj hcε using fun m ↦ exists_contDiff_norm_iteratedFDeriv_smul_le m (ha m)
    (hs m) hδ (ε := (1 / 2 : ℝ) ^ m) (by positivity)
  have hterm (m : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × E ↦ c m p.1 • a m p.2) :=
    ((hc m).comp contDiff_fst).smul ((ha m).comp contDiff_snd)
  have hterms (m : ℕ) : HasCompactSupport (fun p : ℝ × E ↦ c m p.1 • a m p.2) :=
    .intro ((hcs m).prod (hs m)) fun p hp ↦ by
      rcases not_and_or.1 hp with h | h
      · rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport h, smul_zero]
  choose B _ hB using fun m k ↦ (hterms m).exists_bound_iteratedFDeriv (hterm m) k
  -- Beyond the order `k`, the terms have `k`-th derivatives bounded by a geometric series.
  let u : ℕ → ℕ → ℝ := fun k m ↦ if k < m then (1 / 2) ^ m else B m k
  have hu (k : ℕ) : Summable (u k) := by
    refine (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_gt_atTop k] with m hm
    simp [u, hm]
  have hbound (k m : ℕ) (p : ℝ × E) :
      ‖iteratedFDeriv ℝ k (fun p : ℝ × E ↦ c m p.1 • a m p.2) p‖ ≤ u k m := by
    by_cases hk : k < m
    · simpa only [u, ite_eq_left hk] using hcε m k hk p
    · simpa only [u, ite_eq_right hk] using hB m k k le_rfl p
  refine ⟨c, hc, hcδ, hcj, contDiff_tsum hterm (fun k _ ↦ hu k) fun k m p _ ↦ hbound k m p,
    fun k p ↦ ?_⟩
  rw [iteratedFDeriv_tsum_apply hterm (fun k _ ↦ hu k) (fun k m p _ ↦ hbound k m p) (by simp) p]
  exact (Summable.of_norm_bounded (hu k) fun m ↦ hbound k m p).hasSum

end TauCeti
