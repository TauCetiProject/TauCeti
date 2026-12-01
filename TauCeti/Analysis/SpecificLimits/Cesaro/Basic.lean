/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Cesàro averages under shifts, finite modifications, and real cutoffs

* `TauCeti.tendsto_cesaro_congr_of_eventuallyEq`, `TauCeti.tendsto_cesaro_comp_add_iff`:
  finite-modification and index-shift invariance.
* `TauCeti.tendsto_inv_smul_sum_Icc_floor`: real-cutoff Cesàro mean for convergent sequences.
-/

public section

open Filter Finset Topology

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Changing finitely many terms does not alter convergence or limit of Cesàro averages. -/
theorem tendsto_cesaro_congr_of_eventuallyEq {f g : ℕ → E} {L : E} (hfg : f =ᶠ[atTop] g) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), f i) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), g i) atTop (𝓝 L) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfg
  have hlim := tendsto_inv_succ_smul_const (𝕜 := ℝ) (∑ i ∈ range N, (f i - g i))
  have hdiff : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), f i -
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), g i) atTop (𝓝 0) := by
    refine hlim.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩); dsimp only
    rw [← smul_sub, ← sum_sub_distrib, ← sum_range_add_sum_Ico _ (by omega : N ≤ n + 1),
      sum_eq_zero (s := Ico N (n + 1)) fun i hi ↦ by rw [hN i (mem_Ico.mp hi).1, sub_self],
      add_zero]
  exact ⟨fun hf ↦ by simpa using hf.sub hdiff, fun hg ↦ by simpa using hdiff.add hg⟩

/-- Shifting the index of a sequence by `m` preserves Cesàro limits. -/
theorem tendsto_cesaro_comp_add_iff {f : ℕ → E} {L : E} (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), f (i + m)) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), f i) atTop (𝓝 L) := by
  have hsum (n : ℕ) : ∑ i ∈ range (n + 1), f (i + m) + ∑ i ∈ range m, f i =
      ∑ i ∈ range (n + m + 1), f i := by
    conv_rhs => rw [(by omega : n + m + 1 = m + (n + 1)), sum_range_add, add_comm]
    exact congrArg (· + ∑ i ∈ range m, f i) (sum_congr rfl fun i _ ↦ by rw [Nat.add_comm])
  have hprefix : Tendsto (fun n : ℕ ↦ ((n + m + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range m, f i)
      atTop (𝓝 0) :=
    ((tendsto_inv_succ_smul_const (𝕜 := ℝ) (∑ i ∈ range m, f i)).comp
      (tendsto_add_atTop_nat m)).congr fun n ↦ by simp
  have hratio : Tendsto (fun n : ℕ ↦ ((n + m + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
    (tendsto_add_div_succ ((m : ℝ) + 1)).congr fun n ↦ by push_cast; ring
  have hratio_inv :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [inv_one] using (hratio.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
  conv_rhs => rw [← Filter.tendsto_add_atTop_iff_nat m]
  refine ⟨fun hB ↦ ?_, fun hA ↦ ?_⟩
  · refine Tendsto.congr (fun n ↦ ?_)
      (by simpa only [one_smul, add_zero] using (hratio_inv.smul hB).add hprefix)
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity), one_div, ← smul_add,
      hsum n]
  · refine Tendsto.congr (fun n ↦ ?_)
      (by simpa only [one_smul, sub_zero] using hratio.smul (hA.sub hprefix))
    rw [← smul_sub, ← hsum n, add_sub_cancel_right, smul_smul, div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ (by positivity), one_mul]

end Seminormed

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

end TauCeti
