/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Smooth dyadic partitions acting on Schwartz functions

Let `ψ₀, ψ₁, ψ₂, …` be a smooth inhomogeneous dyadic partition (`TauCeti.IsDyadicPartition`). For
every Schwartz function `f` the series `∑ⱼ ψⱼ f` converges to `f` unconditionally in the Schwartz
topology. Indeed, `∑_{j ∈ t} ψⱼ - 1` has derivatives bounded uniformly in the finite set `t` of
indices, and it vanishes on a ball whose radius tends to infinity with `t`.

## Main declarations

* `TauCeti.IsDyadicFamily.hasTemperateGrowth`: the pieces of a dyadic family have temperate growth.
* `TauCeti.IsDyadicPartition.hasSum_smulLeftCLM`: `∑ⱼ ψⱼ f = f` in `𝓢(E, F)`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
-/

public section

open scoped SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : ℕ → E → ℝ}

/-- The pieces of a dyadic family have temperate growth. -/
theorem IsDyadicFamily.hasTemperateGrowth (hψ : IsDyadicFamily ψ) (j : ℕ) :
    (ψ j).HasTemperateGrowth :=
  (hψ.hasCompactSupport j).hasTemperateGrowth (hψ.contDiff j)

/-- **A dyadic partition of unity converges in Schwartz space:** for every Schwartz function `f`,
the series `∑ⱼ ψⱼ f` converges unconditionally to `f` in `𝓢(E, F)`. -/
theorem IsDyadicPartition.hasSum_smulLeftCLM (hψ : IsDyadicPartition ψ) (f : 𝓢(E, F)) :
    HasSum (fun j ↦ SchwartzMap.smulLeftCLM F (ψ j) f) f := by
  choose C hC using hψ.exists_sum_norm_iteratedFDeriv_le
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  have hC0 (i : ℕ) : 0 ≤ C i := by simpa using hC i ∅ 0
  rw [HasSum, (schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  set K := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * (C i + 1) * SchwartzMap.seminorm ℝ (k + 1) (n - i) f
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ by have := hC0 i; positivity
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((K / ε + 1) / a) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ ha] at hN
  have hρ : 0 < 2 ^ N * a - 1 := by have := div_nonneg hK hε.le; linarith
  filter_upwards [Filter.eventually_ge_atTop (Finset.range N)] with t ht
  -- The partial sum minus `f` is `f` times `∑_{j ∈ t} ψⱼ - 1`, which vanishes on a large ball.
  refine (SchwartzMap.seminorm_le_of_eq_smul_of_eq_zero (h := fun y ↦ ∑ j ∈ t, ψ j y - 1)
    ((ContDiff.sum fun j _ ↦ hψ.contDiff j).sub contDiff_const)
    (B := fun i ↦ C i + 1) (fun i y ↦ ?_) hρ (fun y hy ↦ ?_)
    (f := f) (fun y ↦ ?_) k n).trans_lt ?_
  · have hs (j : ℕ) : ContDiffAt ℝ i (ψ j) y := ((hψ.contDiff j).of_le (mod_cast le_top)).contDiffAt
    rw [fun_iteratedFDeriv_sub_apply (ContDiffAt.sum fun j _ ↦ hs j) contDiffAt_const,
      iteratedFDeriv_fun_sum_apply fun j _ ↦ hs j]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (hC i t y)) ?_)
    rcases i with _ | i
    · simp
    · simp [iteratedFDeriv_succ_const]
  · rw [sub_eq_zero]
    refine (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_).unique (hψ.hasSum y)
    by_contra h
    have hj : N ≤ j := by simpa using fun h ↦ hj (ht h)
    have : 2 ^ N * a ≤ 2 ^ j * a := by gcongr; exact one_le_two
    linarith [(hab j y h).2]
  · simp [SchwartzMap.smulLeftCLM_apply_apply (hψ.hasTemperateGrowth _), sub_smul,
      Finset.sum_smul]
  · rw [div_lt_iff₀ hρ]
    calc K = ε * (K / ε) := by field_simp
      _ < ε * (2 ^ N * a - 1) := by gcongr; linarith

end TauCeti
