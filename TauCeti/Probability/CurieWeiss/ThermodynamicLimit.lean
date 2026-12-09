/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CurieWeiss.Law

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Limits

/-!
# The thermodynamic limit of the Curie–Weiss pressure

For every real inverse temperature `β` and field `h`, the pressure per spin
`log (partitionFunction N β h) / N` converges to the variational pressure `pressure β h`.
The binomial–entropy estimates bound it above by `pressure β h + log (N + 1) / N`.
For the lower bound, approximate a maximiser of the variational problem by magnetisation
levels `(N - 2 k) / N` and use the lower estimate on that level. This argument also covers
negative inverse temperatures.

## References

* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Proposition 2.5, (2.6), and Theorem 2.8,
  (2.14). The proof uses the elementary binomial–entropy bounds in place of Stirling's formula.
-/

public section

open Filter Real Set Topology

namespace TauCeti.CurieWeiss

/-- The finite-volume pressure is at most the variational pressure plus the entropy of
choosing one of the `N + 1` magnetisation levels, divided by `N`. -/
theorem log_partitionFunction_div_le {N : ℕ} (hN : 0 < N) (β h : ℝ) :
    log (partitionFunction N β h) / N ≤ pressure β h + log (N + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog := log_le_log (partitionFunction_pos N β h) (partitionFunction_le N β h)
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
  rw [div_le_iff₀ hN']
  calc log (partitionFunction N β h) ≤ log (N + 1) + N * pressure β h := hlog
    _ = (pressure β h + log (N + 1) / N) * N := by field_simp; ring

/-- Every magnetisation level gives a lower bound for the finite-volume pressure, with
error `log (N + 1) / N`. -/
theorem sub_log_div_le_log_partitionFunction_div {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (β h : ℝ) :
    h * (((N : ℝ) - 2 * k) / N) - freeEnergy β (((N : ℝ) - 2 * k) / N) -
        log (N + 1) / N ≤ log (partitionFunction N β h) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog := log_le_log (by positivity) (exp_div_le_partitionFunction β h hk)
  rw [log_div (exp_pos _).ne' (by positivity), log_exp] at hlog
  rw [le_div_iff₀ hN']
  calc _ = N * (h * (((N : ℝ) - 2 * k) / N) -
        freeEnergy β (((N : ℝ) - 2 * k) / N)) - log (N + 1) := by field_simp
    _ ≤ log (partitionFunction N β h) := hlog

/-- Every `m ∈ [-1, 1]` is a limit of magnetisation levels with valid indices `k ≤ N`.
The index is the integer part of `((1 - m) / 2) N`. -/
theorem exists_tendsto_magnetization_levels {m : ℝ} (hm : m ∈ Icc (-1) 1) :
    ∃ k : ℕ → ℕ, (∀ N, k N ≤ N) ∧
      Tendsto (fun N : ℕ ↦ ((N : ℝ) - 2 * k N) / N) atTop (𝓝 m) := by
  let a := (1 - m) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [hm.2]
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith [hm.1]
  refine ⟨fun N ↦ ⌊a * N⌋₊, fun N ↦ ?_, ?_⟩
  · apply Nat.floor_le_of_le
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · have hfloor := (tendsto_nat_floor_mul_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hfloor.const_mul 2)
    have heq : 1 - 2 * a = m := by dsimp [a]; ring
    rw [heq] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    dsimp
    field_simp

/-- **The thermodynamic limit of the pressure.** For all real inverse temperatures and
fields, `log Z_N / N` tends to the variational pressure. -/
theorem tendsto_log_partitionFunction_div (β h : ℝ) :
    Tendsto (fun N : ℕ ↦ log (partitionFunction N β h) / N) atTop (𝓝 (pressure β h)) := by
  obtain ⟨m, hm, hmax⟩ := exists_eq_pressure β h
  obtain ⟨k, hk, hlevels⟩ := exists_tendsto_magnetization_levels hm
  have herror := tendsto_log_add_one_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcont : Continuous (fun m ↦ h * m - freeEnergy β m) := by fun_prop
  have hlower := (hcont.tendsto m |>.comp hlevels).sub herror
  rw [hmax, sub_zero] at hlower
  have hupper := (tendsto_const_nhds (x := pressure β h)).add herror
  rw [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact sub_log_div_le_log_partitionFunction_div hN (hk N) β h
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact log_partitionFunction_div_le hN β h

end TauCeti.CurieWeiss
