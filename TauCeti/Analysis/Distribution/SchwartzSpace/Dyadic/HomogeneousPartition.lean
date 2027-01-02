/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Smooth homogeneous dyadic partitions acting on Schwartz functions

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) and let `f` be a Schwartz function. The pieces `ψⱼ` vanish
at the origin, and the sum of the series `∑ⱼ ψⱼ f` is `f` only on `E \ {0}`. So the series cannot
converge to `f` in the Schwartz topology unless `f` vanishes at the origin. This file shows that it
does converge as far as `f` is flat there: if the derivatives of `f` of order at most `N` vanish at
the origin, then `∑ⱼ ψⱼ f = f` in every Schwartz seminorm with at most `N` derivatives.

The estimate behind this is explicit. The multiplier `h = ∑_{j ∈ t} ψⱼ - 1` satisfies the
scale-invariant bounds `‖y‖ ^ i ‖D^i h(y)‖ ≤ Bᵢ` uniformly in the finite set `t`, and it vanishes on
an annulus `ε < ‖y‖ < ε⁻¹`, where `ε → 0` as `t` grows. By the Leibniz rule it remains to bound
`‖y‖ ^ k ‖D^i h(y)‖ ‖D^{n - i} f(y)‖` off the annulus. For `‖y‖ ≤ ε` the flatness of `f` gives
`‖D^{n - i} f(y)‖ ≤ M ‖y‖ ^ (i + 1)`, and for `‖y‖ ≥ ε⁻¹` the decay of `f` gives one more power of
`‖y‖⁻¹`. Both regions contribute `O(ε)`; this is
`SchwartzMap.seminorm_le_mul_of_eq_smul_of_iteratedFDeriv_eq_zero`.

## Main declarations

* `TauCeti.IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub`: the convergence of
  `∑ⱼ ψⱼ f` to `f` for `f` flat at the origin.

## References

* J. Peetre, *New thoughts on Besov spaces*, Duke University Mathematics Series 1, 1976, Chapter 3.
-/

public section

open Filter Topology
open scoped ContDiff SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace TauCeti

variable {ψ : ℤ → E → ℝ}

/-- **A homogeneous dyadic partition of unity converges on functions flat at the origin.** If the
derivatives of order at most `N` of a Schwartz function `f` vanish at the origin, then `∑ⱼ ψⱼ f`
converges to `f`, unconditionally, in every Schwartz seminorm with at most `N` derivatives. -/
theorem IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub
    (hψ : IsHomogeneousDyadicPartition ψ) {f : 𝓢(E, F)} {N : ℕ}
    (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    Tendsto (fun t : Finset ℤ ↦ SchwartzMap.seminorm ℝ k n
      (∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f)) atTop (𝓝 0) := by
  choose C hC using hψ.exists_norm_pow_mul_sum_norm_iteratedFDeriv_le
  -- The multiplier `∑_{j ∈ t} ψⱼ - 1` satisfies scale-invariant bounds uniformly in `t`.
  have hB (t : Finset ℤ) (i : ℕ) (y : E) :
      ‖y‖ ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ ∑ j ∈ t, ψ j y - 1) y‖ ≤ C i + 1 := by
    have hs (j : ℤ) : ContDiffAt ℝ i (ψ j) y := ((hψ.contDiff j).of_le (mod_cast le_top)).contDiffAt
    rw [fun_iteratedFDeriv_sub_apply (ContDiffAt.sum fun j _ ↦ hs j) contDiffAt_const,
      iteratedFDeriv_fun_sum_apply fun j _ ↦ hs j]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      (hC i t y)) ?_
    rcases i with _ | i
    · simp
    · simp [iteratedFDeriv_succ_const]
  set K := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C i + 1) *
    (SchwartzMap.seminorm ℝ 0 (N + 1) f + SchwartzMap.seminorm ℝ (k + 1) (n - i) f)
  -- So it suffices that it vanishes on the annulus `ε < ‖y‖ < ε⁻¹` for large `t`.
  have hbound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ t : Finset ℤ in atTop,
      SchwartzMap.seminorm ℝ k n (∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f) ≤ K * ε := by
    filter_upwards [hψ.eventually_sum_eq_one hε ε⁻¹] with t ht
    refine SchwartzMap.seminorm_le_mul_of_eq_smul_of_iteratedFDeriv_eq_zero
      ((ContDiff.sum fun j _ ↦ hψ.contDiff j).sub contDiff_const) (hB t) hε hε1
      (fun y h1 h2 ↦ sub_eq_zero.2 (ht y h1.le h2.le)) (fun y ↦ ?_) hf k hn
    simp [SchwartzMap.smulLeftCLM_apply_apply (hψ.hasTemperateGrowth _), sub_smul, Finset.sum_smul]
  have hK : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.const_mul K).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun t ↦ ha.trans_le (apply_nonneg _ _),
    fun a ha ↦ ?_⟩
  obtain ⟨ε, hεa, hε, hε1⟩ :=
    ((hK.eventually (gt_mem_nhds ha)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact (hbound hε hε1).mono fun t ht ↦ ht.trans_lt hεa

end TauCeti
