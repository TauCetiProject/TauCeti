/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Cesàro means

For a convergent sequence `a : ℕ → E` in a real normed space, the discrete Cesàro theorem
(`Filter.Tendsto.cesaro_smul`) extends immediately to the real-cutoff average
`x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n` (`TauCeti.tendsto_inv_smul_sum_Icc_floor`) by asymptotic
equivalence `⌊x⌋₊ ~ x`.

Conversely, if the Cesàro means `n⁻¹ • ∑_{i < n} u i` of a sequence converge, the terms grow
sublinearly: `n⁻¹ • u n → 0` (`TauCeti.tendsto_inv_smul_of_cesaro`), since `u n` is the difference
of consecutive partial sums. With `Filter.Tendsto.partialSups_div` this shows that the largest of
the first `n` terms is `o(n)`, which is how the maxima of a stationary sequence are controlled by
the ergodic theorem.

## Main results

* `TauCeti.tendsto_inv_smul_sum_Icc_floor`: real-cutoff Cesàro mean for convergent sequences.
* `TauCeti.tendsto_inv_smul_of_cesaro`: the terms of a Cesàro convergent sequence are `o(n)`.
-/

public section

open Filter Finset Topology

namespace TauCeti

/-- A sequence in a normed space converging to `l` has real-cutoff Cesàro mean
`x⁻¹ • ∑ n ∈ Icc 1 ⌊x⌋₊, a n → l`. -/
theorem tendsto_inv_smul_sum_Icc_floor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {l : E} (ha : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun x : ℝ ↦ x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) atTop (𝓝 l) := by
  have hces' : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)⁻¹ • ∑ n ∈ Finset.range ⌊x⌋₊, a (n + 1))
      atTop (𝓝 l) :=
    (ha.comp (tendsto_add_atTop_nat 1)).cesaro_smul.comp tendsto_nat_floor_atTop
  have hces : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
      atTop (𝓝 l) := by
    simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
      add_comm 1] using hces'
  exact ((Asymptotics.isEquivalent_nat_floor (R := ℝ)).inv.smul
    Asymptotics.IsEquivalent.refl).tendsto_nhds hces

/-- **The terms of a Cesàro convergent sequence are sublinear.** If the Cesàro means
`n⁻¹ • ∑_{i < n} u i` converge, then `n⁻¹ • u n → 0`. -/
theorem tendsto_inv_smul_of_cesaro {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {l : E}
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, u i) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • u n) atTop (𝓝 0) := by
  -- `n⁻¹ • u n = (1 + n⁻¹) • (n + 1)⁻¹ • ∑_{i < n + 1} u i - n⁻¹ • ∑_{i < n} u i` for `n ≠ 0`.
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat).smul
    (hc.comp (tendsto_add_atTop_nat 1))).sub hc
  rw [add_zero, one_smul, sub_self] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hinv : (1 + (n : ℝ)⁻¹) * ((n + 1 : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    push_cast
    field_simp
  simp only [Function.comp_apply, smul_smul, hinv, sum_range_succ, smul_add,
    add_sub_cancel_left]

end TauCeti
