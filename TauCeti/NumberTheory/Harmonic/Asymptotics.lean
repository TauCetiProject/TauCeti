/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Limits of differences of harmonic numbers

For positive `a` and `b`, `TauCeti.tendsto_harmonic_mul_sub_harmonic_mul` gives the limit
`H_{aN} - H_{bN} → log a - log b`. This isolates the logarithmic contribution when comparing
harmonic sums at scaled cutoffs, as in Gauss's digamma formula.
-/

public section

open Filter Topology Real

namespace TauCeti

/-- The harmonic numbers along two arithmetic progressions of indices: for positive integers
`a` and `b`, `H_{aN} - H_{bN} → log a - log b` as `N → ∞`.
Generalizes B. Braams’s `tendsto_harmonic_sub_harmonic_mul` in
`lean-DLMF/DLMF/Gamma/SpecialValues.lean` (https://github.com/bjbraams/lean-DLMF). -/
theorem tendsto_harmonic_mul_sub_harmonic_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ (harmonic (a * N) : ℝ) - harmonic (b * N)) atTop
      (𝓝 (log a - log b)) := by
  have hmul {c : ℕ} (hc : 0 < c) : Tendsto (fun N : ℕ ↦ c * N) atTop atTop :=
    tendsto_id.const_mul_atTop' hc
  have h := ((tendsto_harmonic_sub_log.comp (hmul ha)).sub
    (tendsto_harmonic_sub_log.comp (hmul hb))).add_const (log a - log b)
  rw [sub_self, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN : (N : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, Nat.cast_mul, log_mul (Nat.cast_pos.2 ha).ne' hN,
    log_mul (Nat.cast_pos.2 hb).ne' hN]
  ring

end TauCeti
